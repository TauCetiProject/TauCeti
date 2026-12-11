/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Idempotent
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.MatchingPair
public import TauCeti.RingTheory.Hilbert90.TameLevel
public import TauCeti.RingTheory.ProfiniteRing
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.Hilbert90.Unitary

/-!
# Split cocycles at a principal congruence level

Let `O` be a profinite commutative ring with involution (`TauCeti.IsProfiniteRing O`), `R` an
`O`-algebra with compatible involution such that `ι = algebraMap O R` is injective. Let
`σ : R →+* R` commute with `star`, and let `τ : O →+* O` satisfy `ι ∘ τ = σ ∘ ι` (so `τ` commutes
with `star` too), have an element `e` of trace `∑ i < p, τ ^ i e = 1`, fix some `c` with
`c - star c` a unit, and be tame (`TauCeti.TameHilbert90.IsTameAtLevel`) at a `star`-fixed level
`m`. Let
`u, v` satisfy `ι m * v = ι u`, `ι u * v = v` and `u * m = m`, so that `ι u` is an idempotent
(`IsIdempotentElem.of_mul_eq_of_mul_eq`), and let `L` be the group of unitary `g` over `R` such
that `v • (g - 1)` has entries in `O`.

For `s ∈ L`, the matrix `1 + m • Y`, where `ι Y = v • (s - 1)`, is a unitary lift over `O` of the
cut of `s` at `ι u`. If `s` has twisted norm `1`, so does this lift, and Hilbert 90 at the level `m`
(`IsTameAtLevel.exists_mem_unitaryGroupOf_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing`, in
`TauCeti.TameHilbert90`) splits it by a unitary `1 + m • W`, whose image in `R` lies in `L` and
splits `s` on the support of `ι u`.

## Main results

* `Matrix.twistedCocycleSplitsOn_unitaryCuts_of_congruence`: the cocycles of `L` for the entrywise
  action of `σ` split on the support of `ι u`
  (`MonoidHom.TwistedCocycleSplitsOn (Matrix.unitaryCuts hu) (Matrix.unitaryMap σ hσ) p {true} L`).

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean`, declaration
`New.cocyclesSplit_and_isMatchingPair_of_congruence` (its first conclusion). Here `ι` need only be
injective rather than `O` integrally closed in `R`; `u * M = m` is replaced by `u * m = m`; the
tameness `IsTameAtLevel τ p 0` is replaced by the trace-one element `e`; the `σ`-stability of `L`
and the commutation of `τ` with `star` (which follows from that of `σ`) are not assumed.
-/

public section

open TauCeti TauCeti.TameHilbert90

namespace Matrix

variable {O R n : Type*} [CommRing O] [StarRing O] [CommRing R]
  [StarRing R] [Algebra O R] [StarModule O R] [Fintype n] [DecidableEq n]

/-- The lift in `Matrix.twistedCocycleSplitsOn_unitaryCuts_of_congruence`. Let `O` be profinite,
`ι = algebraMap O R` injective with `ι ∘ τ = σ ∘ ι`, and `τ` tame at the `star`-fixed level `m`,
with an element of trace `1` and fixing some `c` with `c - star c` a unit. Let
`ι m * v = ι u`, `ι u * v = v`, `star v = v` and `σ (ι u) = ι u`. If `s` is unitary of twisted
norm `1` with `ι Y = v • (s - 1)`, then some unitary `t = 1 + ι m • ι W` over `R`, with `W` over
`O`, satisfies `cut s * σ t = t`, the cut being taken at `ι u`. -/
private theorem exists_unitary_cut_mul_map_eq [IsProfiniteRing O]
    (h_inj : Function.Injective (algebraMap O R)) {τ : O →+* O} {p : ℕ} {m e c u : O}
    (h_tame : IsTameAtLevel τ p m) (he : ∑ i ∈ Finset.range p, (τ ^ i) e = 1) (hc : τ c = c)
    (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) {σ : R →+* R}
    (hσ : ∀ x, σ (star x) = star (σ x))
    (hιτ : ∀ x, algebraMap O R (τ x) = σ (algebraMap O R x)) {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hv_star : star v = v) (hu : IsIdempotentElem (algebraMap O R u))
    (hσu : σ (algebraMap O R u) = algebraMap O R u) {s : unitary (Matrix n n R)}
    {Y : Matrix n n O} (hY : Y.map (algebraMap O R) = v • ((s : Matrix n n R) - 1))
    (hN : (unitaryMap σ hσ).twistedNorm p s = 1) :
    ∃ t : unitary (Matrix n n R), ∃ W : Matrix n n O,
      (t : Matrix n n R) = 1 + algebraMap O R m • W.map (algebraMap O R) ∧
      hu.cut (s : Matrix n n R) * (t : Matrix n n R).map σ = t := by
  set ι := algebraMap O R
  have hτ_star (x : O) : τ (star x) = star (τ x) :=
    h_inj (by rw [hιτ, algebraMap_star_comm, hσ, ← hιτ, algebraMap_star_comm])
  -- The cut `U` at `ι u` and the map `F` from `GL n O` to matrices over `R` are equivariant.
  let U := unitaryCuts (n := n) hu true
  let F : GL n O →* Matrix n n R := (RingHom.mapMatrix ι).toMonoidHom.comp (Units.coeHom _)
  have hU (x : unitary (Matrix n n R)) :
      U (unitaryMap σ hσ x) = (RingHom.mapMatrix σ).toMonoidHom (U x) := by
    simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply] using
      unitaryCuts_unitaryMap hu hσ hσu true x
  have hF (x : GL n O) :
      F (GeneralLinearGroup.map τ x) = (RingHom.mapMatrix σ).toMonoidHom (F x) := by
    ext i j
    simp [F, hιτ]
  have hF_inj : Function.Injective F := fun x y h ↦ Units.ext (map_injective h_inj h)
  have h_rel := conjTranspose_mul_one_add_smul_eq_neg h_inj (by rw [hmv, huv]) hv_star
    (mem_unitary_iff_conjTranspose.1 s.property).1 hY
  -- `S = 1 + m • Y` is a unitary matrix over `O` lifting the cut of `s`, of twisted norm `1`.
  have hS : 1 + m • Y ∈ unitary (Matrix n n O) := mem_unitaryGroup_iff'.2 (by
    rw [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hm_star,
      add_mul, one_mul, smul_mul_assoc, h_rel, smul_neg, add_neg_cancel_right])
  let S : GL n O := Unitary.toUnits ⟨_, hS⟩
  have hFS : F S = U s := by
    simp only [F, S, U, MonoidHom.comp_apply, Units.coeHom_apply, Unitary.val_toUnits_apply,
      unitaryCuts_true_apply, IsIdempotentElem.cut_apply]
    simp [Matrix.map_add, Matrix.map_smul', hY, smul_smul, hmv]
    module
  have hS_norm : MonoidHom.twistedNorm (GeneralLinearGroup.map τ) p S = 1 := hF_inj (by
    rw [MonoidHom.map_twistedNorm F hF, hFS, ← MonoidHom.map_twistedNorm U hU, hN, map_one,
      map_one])
  obtain ⟨g, hg, W, hgS, hW⟩ :=
    h_tame.exists_mem_unitaryGroupOf_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing he
      hτ_star hc hc_unit hm_star (s := S)
      (by simpa [mem_unitaryGroupOf_iff, S] using Unitary.star_mul_self_of_mem hS)
      (Unitary.val_toUnits_apply _) hS_norm
  have hgW : 1 + m • W ∈ unitary (Matrix n n O) :=
    hW ▸ mem_unitaryGroup_iff'.2 (by simpa using mem_unitaryGroupOf_iff.1 hg)
  refine ⟨⟨_, map_mem_unitary ι algebraMap_star_comm hgW⟩, W,
    by simp [Matrix.map_add _ (map_add ι), Matrix.map_smul' _ _ _ (map_mul ι), ι, -algebraMap_smul],
    ?_⟩
  have hFg : F g = (1 + m • W).map ι := by simp [F, hW]
  have h := congrArg F hgS
  rw [map_mul, hF, hFS, hFg] at h
  simpa only [U, unitaryCuts_true_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    RingHom.mapMatrix_apply] using h

/-- **Split cocycles at a congruence level.** Let `O` be profinite (`TauCeti.IsProfiniteRing O`)
and let `τ` be tame at the `star`-fixed level `m`, with
an element of trace `1` and fixing some `c` with `c - star c` a unit, and let the injective
`ι = algebraMap O R` carry `τ` to `σ`, which commutes with `star`. Let `ι m * v = ι u`,
`ι u * v = v` and `u * m = m`, and let `L` be the group of unitary `g` such that `v • (g - 1)`
has entries in `O`. Then the cocycles of `L` for the entrywise action of `σ` split on the support
of the idempotent `ι u` (see `Matrix.twistedCocycleSplitsOn_unitaryCuts_iff`). -/
theorem twistedCocycleSplitsOn_unitaryCuts_of_congruence [IsProfiniteRing O]
    (h_inj : Function.Injective (algebraMap O R)) {τ : O →+* O} {p : ℕ} {m e c u : O}
    (h_tame : IsTameAtLevel τ p m) (he : ∑ i ∈ Finset.range p, (τ ^ i) e = 1) (hc : τ c = c)
    (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) (hum : u * m = m) {σ : R →+* R}
    (hσ : ∀ x, σ (star x) = star (σ x))
    (hιτ : ∀ x, algebraMap O R (τ x) = σ (algebraMap O R x)) {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    {L : Subgroup (unitary (Matrix n n R))}
    (hL : ∀ g, g ∈ L ↔
      ∃ Y : Matrix n n O, Y.map (algebraMap O R) = v • ((g : Matrix n n R) - 1)) :
    MonoidHom.TwistedCocycleSplitsOn (unitaryCuts (.of_mul_eq_of_mul_eq hmv huv (.all _ _)))
      (unitaryMap σ hσ) p {true} L := by
  set ι := algebraMap O R
  have hu : IsIdempotentElem (ι u) := .of_mul_eq_of_mul_eq hmv huv (.all _ _)
  have hum' : ι u * ι m = ι m := by rw [← map_mul, hum]
  -- `ι u` and `v` are determined by `ι m`, so `star` and `σ`, which fix `ι m`, fix them.
  have h_fixed {φ : R →+* R} (hφ : φ (ι m) = ι m) : ι u = φ (ι u) ∧ v = φ v :=
    TauCeti.eq_and_eq_of_mul_eq_of_mul_eq hmv huv hum' (by rw [← hφ, ← map_mul, hmv])
      (by rw [← map_mul, huv]) (by rw [← hφ, ← map_mul, hum'])
  have hv_star : star v = v := (h_fixed (φ := starRingEnd R)
    (by rw [starRingEnd_apply, ← algebraMap_star_comm, hm_star])).2.symm
  have hσu := (h_fixed (by rw [← hιτ, h_tame.map_level])).1.symm
  rw [twistedCocycleSplitsOn_unitaryCuts_iff]
  intro s hs hN
  obtain ⟨Y, hY⟩ := (hL s).1 hs
  -- `t = ι (1 + m • W)` is `1` off the support of `ι u` and splits `s` on it.
  obtain ⟨t, W, ht, hst⟩ := exists_unitary_cut_mul_map_eq h_inj h_tame he hc hc_unit hm_star hσ
    hιτ hmv huv hv_star hu hσu hY hN
  have hum0 : (1 - ι u) * ι m = 0 := by rw [sub_mul, one_mul, hum', sub_self]
  have ht_off : (1 - ι u) • (t : Matrix n n R) = (1 - ι u) • 1 := by
    rw [ht, smul_add, smul_smul, hum0, zero_smul, add_zero]
  refine ⟨t, (hL t).2 ⟨u • W, ?_⟩, ht_off, ?_⟩
  · rw [ht, add_sub_cancel_left, smul_smul, mul_comm, hmv, Matrix.map_smul' _ _ _ (map_mul ι)]
  have hUt : unitaryCuts hu true t = t := by
    rw [unitaryCuts_true_apply, IsIdempotentElem.cut_apply, ← ht_off, ← add_smul,
      add_sub_cancel, one_smul]
  have hUt_inv : unitaryCuts hu true t⁻¹ = ((t⁻¹ : unitary (Matrix n n R)) : Matrix n n R) :=
    left_inv_eq_right_inv (a := (t : Matrix n n R))
      (by rw [← hUt, ← map_mul, inv_mul_cancel, map_one]) (by simp)
  -- On the support of `ι u`: the cut of `t⁻¹ * s * σ t` is `t⁻¹ * (cut s * σ t) = t⁻¹ * t = 1`.
  rw [← IsIdempotentElem.cut_eq_one_iff hu, ← unitaryCuts_true_apply]
  calc unitaryCuts hu true (t⁻¹ * s * unitaryMap σ hσ t)
      = unitaryCuts hu true t⁻¹ * (hu.cut (s : Matrix n n R) * (unitaryCuts hu true t).map σ) := by
        rw [map_mul, map_mul, mul_assoc, unitaryCuts_true_apply hu s,
          unitaryCuts_unitaryMap hu hσ hσu]
    _ = 1 := by rw [hUt, hst, hUt_inv]; simp

end Matrix
