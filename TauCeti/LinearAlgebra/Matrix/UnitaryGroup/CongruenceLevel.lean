/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.Group.Idempotent
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.MatchingPair
public import TauCeti.RingTheory.Hilbert90.TameLevel
public import TauCeti.RingTheory.ProfiniteRing
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.Congruence
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.Hilbert90.SkewCayley
import TauCeti.RingTheory.Hilbert90.Unitary

/-!
# Split cocycles and matching pairs at a principal congruence level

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

When moreover `O` is integrally closed in `R`, the matrix `Y` of `g ∈ L` with a `σ`-fixed
characteristic polynomial `P` has `Yᴴ * (1 + m • Y) = -Y`, and the skew-Cayley construction
(`TauCeti.TameHilbert90.exists_aeval_mul_eq_one_and_isRootQuotient_twistedNorm_of_charpoly`)
gives `z` over `O` such that `1 + m • z`, read in the coordinate `v • (X - 1)`, is a norm root for
`P` (`Matrix.IsNormRoot`, with `ι u` and `D`), for any subgroup `D ≤ Rˣ` containing the units
`1 + ι (m * y)` whose inverse is also of the form `1 + ι (m * y')`. Its root quotients at matrices
`γ ∈ L` lie in `L`. As `σ` fixes `v` and `τ` preserves `O`, `L` is stable under `σ`, so the
indicator function of `L` matches its pull-back along any map (`Matrix.IsMatchingPair`, with
`ι u` and `D`).

## Main results

* `Matrix.twistedCocycleSplitsOn_unitaryCuts_of_congruence`: the cocycles of `L` for the entrywise
  action of `σ` split on the support of `ι u`
  (`MonoidHom.TwistedCocycleSplitsOn (Matrix.unitaryCuts hu) (Matrix.unitaryMap σ hσ) p {true} L`).
* `Matrix.exists_isNormRoot_and_mem_of_congruence`: for `g ∈ L` with a `σ`-fixed characteristic
  polynomial `P` and `D` as above, a norm root for `P` whose unitary root quotients at matrices
  in `L` lie in `L`.
* `Matrix.isMatchingPair_indicator_of_congruence`: for `D` as above, the indicator function of `L`
  and its pull-back along any `j` form a matching pair.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean`, declaration
`New.cocyclesSplit_and_isMatchingPair_of_congruence` (its first conclusion). Here `ι` need only be
injective rather than `O` integrally closed in `R`; `u * M = m` is replaced by `u * m = m`; the
tameness `IsTameAtLevel τ p 0` is replaced by the trace-one element `e`; the `σ`-stability of `L`
and the commutation of `τ` with `star` (which follows from that of `σ`) are not assumed.

`Matrix.exists_isNormRoot_and_mem_of_congruence` and `Matrix.isMatchingPair_indicator_of_congruence`
are adapted from `New.exists_isNormRoot_and_mem_of_mem` and the second conclusion of
`New.cocyclesSplit_and_isMatchingPair_of_congruence` in the same file of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean). Here `u * M = m` is replaced by `u * m = m`, with `D` containing the
units `1 + ι (m * y)` whose inverse is also of the form `1 + ι (m * y')`; the `σ`-stability of
`L` is derived rather than assumed; the tameness at level `0` is replaced by the trace-one
element `e`; the values of the indicator functions lie in any type with `0` and `1`.
-/

public section

open TauCeti TauCeti.TameHilbert90

namespace Matrix

universe uO uR un

variable {O : Type uO} {R : Type uR} {n : Type un} [CommRing O] [StarRing O] [CommRing R]
  [StarRing R] [Algebra O R] [StarModule O R] [Fintype n] [DecidableEq n]

/-- If the injective `ι = algebraMap O R` carries `τ` to `σ`, which commutes with `star`, then `τ`
commutes with `star`. -/
private theorem map_star_of_algebraMap_map {τ : O →+* O} {σ : R →+* R}
    (h_inj : Function.Injective (algebraMap O R)) (hσ : ∀ x, σ (star x) = star (σ x))
    (hιτ : ∀ x, algebraMap O R (τ x) = σ (algebraMap O R x)) (x : O) :
    τ (star x) = star (τ x) :=
  h_inj (by rw [hιτ, algebraMap_star_comm, hσ, ← hιτ, algebraMap_star_comm])

omit [StarRing O] [StarRing R] [StarModule O R] in
/-- Let `ι m * v = ι u`, `ι u * v = v` and `u * m = m`, for `ι = algebraMap O R`. These relations
determine `ι u` and `v` from `ι m`, so every ring endomorphism `φ` of `R` fixing `ι m` fixes
`ι u` and `v`. -/
private theorem map_eq_and_map_eq_of_congruence {m u : O} {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hum : u * m = m) {φ : R →+* R} (hφ : φ (algebraMap O R m) = algebraMap O R m) :
    φ (algebraMap O R u) = algebraMap O R u ∧ φ v = v := by
  have hum' : algebraMap O R u * algebraMap O R m = algebraMap O R m := by rw [← map_mul, hum]
  obtain ⟨h1, h2⟩ := TauCeti.eq_and_eq_of_mul_eq_of_mul_eq hmv huv hum'
    (by rw [← hφ, ← map_mul, hmv]) (by rw [← map_mul, huv]) (by rw [← hφ, ← map_mul, hum'])
  exact ⟨h1.symm, h2.symm⟩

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
  have hτ_star := map_star_of_algebraMap_map h_inj hσ hιτ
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
  -- `star` and `σ` fix `ι m`, hence `ι u` and `v`.
  have hv_star : star v = v := by
    simpa only [starRingEnd_apply] using (map_eq_and_map_eq_of_congruence hmv huv hum
      (φ := starRingEnd R) (by rw [starRingEnd_apply, ← algebraMap_star_comm, hm_star])).2
  have hσu := (map_eq_and_map_eq_of_congruence hmv huv hum
    (by rw [← hιτ, h_tame.map_level])).1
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

section NormRoot

open Polynomial

omit [StarRing O] [StarRing R] [StarModule O R] in
/-- Applying `Algebra.ofId O R` to the entries of a matrix is `Matrix.map` along
`algebraMap O R`. -/
private theorem ofId_mapMatrix_apply (M : Matrix n n O) :
    (Algebra.ofId O R).mapMatrix M = M.map (algebraMap O R) := by
  ext i j
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Algebra.ofId_apply]

omit [StarRing O] [StarModule O R] in
/-- Let `ι m * v = ι u`, `ι u * v = v` and `u * m = m`, and let `ι = algebraMap O R` carry `τ` to
`σ`, with `τ m = m`. Then the group `L` of unitary `g` such that `v • (g - 1)` has entries in `O`
is stable under `σ`: `σ` fixes `v`, and `τ` maps the entries of `Y` with `ι Y = v • (g - 1)` to
those of the matrix for `σ g`. -/
private theorem unitaryMap_mem_of_congruence {τ : O →+* O} {m u : O} (hτm : τ m = m)
    (hum : u * m = m) {σ : R →+* R} {hσ : ∀ x, σ (star x) = star (σ x)}
    (hιτ : ∀ x, algebraMap O R (τ x) = σ (algebraMap O R x)) {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    {L : Subgroup (unitary (Matrix n n R))}
    (hL : ∀ g, g ∈ L ↔
      ∃ Y : Matrix n n O, Y.map (algebraMap O R) = v • ((g : Matrix n n R) - 1))
    {k : unitary (Matrix n n R)} (hk : k ∈ L) : unitaryMap σ hσ k ∈ L := by
  have hσv := (map_eq_and_map_eq_of_congruence hmv huv hum (by rw [← hιτ, hτm])).2
  obtain ⟨Y, hY⟩ := (hL k).1 hk
  refine (hL _).2 ⟨Y.map τ, ?_⟩
  rw [coe_unitaryMap, Matrix.map_map, show algebraMap O R ∘ τ = σ ∘ algebraMap O R from
    funext hιτ, ← Matrix.map_map, hY]
  ext i j
  by_cases hij : i = j <;> simp [hij, hσv]

/-- The membership step of `Matrix.exists_isNormRoot_and_mem_of_congruence`. Let
`ι m * v = ι u` and `ι u * v = v` with `star m = m`, and let `A`, `A'` be
matrices over `O` with `(1 + ι m • ι A') * (1 + ι m • ι A) = 1`. If `ι u • (a * star Z) = ι u • Z`
for `Z = 1 + ι m • ι A`, then `v • (a - 1)` is the image of `u • (A + (1 + m • A) * A'ᴴ)`. -/
private theorem map_smul_eq_smul_sub_one_of_smul_mul_star_eq {m u : O} {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hm_star : star m = m) {A A' : Matrix n n O}
    (h_inv : (1 + algebraMap O R m • A'.map (algebraMap O R)) *
      (1 + algebraMap O R m • A.map (algebraMap O R)) = 1)
    {a : Matrix n n R}
    (ha : algebraMap O R u • (a * star (1 + algebraMap O R m • A.map (algebraMap O R))) =
      algebraMap O R u • (1 + algebraMap O R m • A.map (algebraMap O R))) :
    (u • (A + (1 + m • A) * A'ᴴ)).map (algebraMap O R) = v • (a - 1) := by
  set ι := algebraMap O R
  let F : Matrix n n O →ₐ[O] Matrix n n R := (Algebra.ofId O R).mapMatrix
  have hF (M : Matrix n n O) : M.map ι = F M := (ofId_mapMatrix_apply M).symm
  have hm_star' : star (ι m) = ι m := by rw [← algebraMap_star_comm, hm_star]
  -- multiply `ι u • (a * star Z) = ι u • Z` on the right by `star Z'`, where `Z' * Z = 1`
  have hU : ι u • a = ι u • ((1 + ι m • F A) * star (1 + ι m • F A')) := by
    have h := congrArg (· * star (1 + ι m • A'.map ι)) ha
    simp only [smul_mul_assoc, mul_assoc, ← star_mul, h_inv, star_one, mul_one] at h
    rwa [hF A, hF A'] at h
  have hva : v • a = v • ((1 + ι m • F A) * star (1 + ι m • F A')) :=
    calc v • a = v • ι u • a := by rw [smul_smul, mul_comm, huv]
      _ = _ := by rw [hU, smul_smul, mul_comm, huv]
  have hstar : star (1 + ι m • F A') = 1 + ι m • (F A')ᴴ := by
    rw [star_add, star_one, star_smul, hm_star', star_eq_conjTranspose]
  rw [hF, map_smul, map_add, map_mul, map_add, map_one, map_smul, ← hF A'ᴴ,
    conjTranspose_map _ (fun x ↦ algebraMap_star_comm x), hF, ← algebraMap_smul R u,
    ← algebraMap_smul R m, smul_sub, hva, hstar, ← hmv]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_add]
  module

/-- The norm root in `Matrix.exists_isNormRoot_and_mem_of_congruence`. Let `O` be integrally closed
in `R`, `ι = algebraMap O R`, `ι m * v = ι u`, `ι u * v = v`, `u * m = m` and `star v = v`, let
`σ` fix `v` and carry `τ` along `ι`, and let `ι Y = v • (g - 1)`. Let `z`, `z'` over `O` be such
that at each root `B` of the characteristic polynomial of `Y`, `(1 + m • z') * (1 + m • z)` is `1`,
and `1 + m • B` is a root quotient of the twisted norm of `1 + m • z` if
`star B * (1 + m • B) = -B`. Then `1 + m • z`, read in the coordinate `v • (X - 1)`, is a norm root
for the characteristic polynomial of `g`, for every `D` containing the units `1 + ι (m * y)` whose
inverse is also of the form `1 + ι (m * y')`. -/
private theorem isNormRoot_map_comp_of_congruence [IsIntegrallyClosedIn O R] {τ : O →+* O}
    {p : ℕ} {m u : O} (hum : u * m = m) {σ : R →+* R}
    (hιτ : ∀ x, algebraMap O R (τ x) = σ (algebraMap O R x)) {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hv_star : star v = v) (hσv : σ v = v) {D : Subgroup Rˣ}
    (hD : ∀ (y y' : O) (h : (1 + algebraMap O R (m * y)) * (1 + algebraMap O R (m * y')) = 1),
      Units.mkOfMulEqOne _ _ h ∈ D)
    {Y : Matrix n n O} {g : Matrix n n R} (hY : Y.map (algebraMap O R) = v • (g - 1))
    {z z' : O[X]}
    (hz : ∀ ⦃A : Type (max uR un)⦄ [Ring A] [StarRing A] [Algebra O A] [StarModule O A] ⦃B : A⦄,
      aeval B Y.charpoly = 0 →
      aeval B ((1 + m • z') * (1 + m • z)) = 1 ∧
      (star B * (1 + m • B) = -B →
        IsRootQuotient (MonoidHom.twistedNorm (Polynomial.mapRingHom τ) p (1 + m • z))
          B (1 + m • B))) :
    IsNormRoot n σ p (algebraMap O R u) D g.charpoly
      (((1 + m • z).map (algebraMap O R)).comp (C v * (X - 1))) := by
  set ι := algebraMap O R
  -- `q r` is `r` read in the coordinate `v • (X - 1)`
  let q : O[X] →+* R[X] := (compRingHom (C v * (X - 1))).comp (mapRingHom ι)
  have hq_apply (r : O[X]) : q r = (r.map ι).comp (C v * (X - 1)) := by simp [q]
  have hqσ (r : O[X]) : q (r.map τ) = (q r).map σ := by
    simp [q, Polynomial.map_map, Polynomial.map_comp, hσv,
      show ι.comp τ = σ.comp ι from RingHom.ext hιτ]
  have hav : ι m * v * v = v := by rw [hmv, huv]
  refine isNormRoot_iff.2 ⟨?_, fun γ hγ ↦ ⟨fun k B hB ↦ ?_, ?_⟩⟩
  · -- off the support of `ι u` the root is `1`, as `(1 - ι u) * ι m = 0`
    have hum0 : (1 - C (ι u)) * C (ι m) = 0 := by
      rw [← C_1, ← C_sub, ← C_mul, sub_mul, one_mul, ← map_mul, hum, sub_self, C_0]
    simp [smul_eq_C_mul, ← mul_assoc, hum0]
  · -- the determinant of the root at `B` is a unit `1 + ι (m * w)`, which `D` contains;
    -- for `hz`, lift the indices of `B` to the universe of `n`
    let f := reindexAlgEquiv O R (Equiv.ulift.{un} (α := Fin k)).symm
    have h0 : aeval (f (v • (B - 1))) Y.charpoly = 0 := by
      rw [aeval_algHom_apply, aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one hY hB,
        map_zero]
    have h1 := (hz h0).1
    rw [aeval_algHom_apply] at h1
    obtain ⟨w, w', h_inv, h_det⟩ := exists_det_one_add_smul_aeval_eq_of_map_eq_smul_sub_one hY hB
      (f.injective (h1.trans (map_one f).symm))
    refine ⟨Units.mkOfMulEqOne _ _ h_inv, hD w w' h_inv, ?_⟩
    rw [Units.val_mkOfMulEqOne, ← h_det, aeval_map_comp_C_mul_X_sub_one, map_add, map_one,
      map_smul]
  · -- at `B = v • (γ - 1)`, `star B * (1 + m • B) = -B`
    have hB : star (v • ((γ : Matrix n n R) - 1)) * (1 + m • v • ((γ : Matrix n n R) - 1)) =
        -(v • ((γ : Matrix n n R) - 1)) := by
      rw [← algebraMap_smul R m, star_eq_conjTranspose]
      exact conjTranspose_smul_sub_one_mul_one_add_smul_eq_neg hav hv_star
        (mem_unitary_iff_conjTranspose.1 γ.property).1
    have hN : MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) p
        (((1 + m • z).map ι).comp (C v * (X - 1))) =
        q (MonoidHom.twistedNorm (mapRingHom τ : O[X] →* O[X]) p (1 + m • z)) := by
      rw [← hq_apply]
      exact (MonoidHom.map_twistedNorm (q : O[X] →* R[X]) (fun r ↦ hqσ r) p _).symm
    have h := (hz (aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one hY
      (by rw [← hγ, aeval_self_charpoly]))).2 hB
    rw [isRootQuotient_iff] at h ⊢
    have hq (r : O[X]) :
        aeval (γ : Matrix n n R) (q r) = aeval (v • ((γ : Matrix n n R) - 1)) r := by
      rw [hq_apply, aeval_map_comp_C_mul_X_sub_one]
    rw [hN, hq]
    rwa [← algebraMap_smul R m (v • ((γ : Matrix n n R) - 1)), smul_smul, hmv] at h

/-- **Norm roots at a congruence level.** In the setting of
`Matrix.twistedCocycleSplitsOn_unitaryCuts_of_congruence`, with `O` integrally closed in `R`, let
`g ∈ L` have a characteristic polynomial `P` fixed by `σ`, and let `D` contain the units
`1 + ι (m * y)` whose inverse is also of the form `1 + ι (m * y')`. Then `P` has a norm root `z`
(`Matrix.IsNormRoot`, with `u` and `D`) such that every unitary root quotient `a` of `ι u • z` at
a unitary `γ ∈ L` with characteristic polynomial `P` lies in `L`. -/
theorem exists_isNormRoot_and_mem_of_congruence [IsProfiniteRing O] [IsIntegrallyClosedIn O R]
    {τ : O →+* O} {p : ℕ} {m e c u : O}
    (h_tame : IsTameAtLevel τ p m) (he : ∑ i ∈ Finset.range p, (τ ^ i) e = 1) (hc : τ c = c)
    (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) (hum : u * m = m) {σ : R →+* R}
    (hσ : ∀ x, σ (star x) = star (σ x))
    (hιτ : ∀ x, algebraMap O R (τ x) = σ (algebraMap O R x)) {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    {L : Subgroup (unitary (Matrix n n R))}
    (hL : ∀ g, g ∈ L ↔
      ∃ Y : Matrix n n O, Y.map (algebraMap O R) = v • ((g : Matrix n n R) - 1))
    {D : Subgroup Rˣ}
    (hD : ∀ (y y' : O) (h : (1 + algebraMap O R (m * y)) * (1 + algebraMap O R (m * y')) = 1),
      Units.mkOfMulEqOne _ _ h ∈ D)
    {g : unitary (Matrix n n R)} (hg : g ∈ L)
    (hP : (g : Matrix n n R).charpoly.map σ = (g : Matrix n n R).charpoly) :
    ∃ z : R[X], IsNormRoot n σ p (algebraMap O R u) D (g : Matrix n n R).charpoly z ∧
      ∀ γ a : unitary (Matrix n n R),
        (γ : Matrix n n R).charpoly = (g : Matrix n n R).charpoly →
        IsRootQuotient (algebraMap O R u • z) (γ : Matrix n n R) (a : Matrix n n R) →
        γ ∈ L → a ∈ L := by
  set ι := algebraMap O R
  have h_inj : Function.Injective ι := IsIntegralClosure.algebraMap_injective O O R
  have hτ_star := map_star_of_algebraMap_map h_inj hσ hιτ
  -- `star` and `σ` fix `ι m`, hence `ι u` and `v`.
  obtain ⟨hu_star, hv_star⟩ : star (ι u) = ι u ∧ star v = v := by
    simpa only [starRingEnd_apply] using map_eq_and_map_eq_of_congruence hmv huv hum
      (φ := starRingEnd R) (by rw [starRingEnd_apply, ← algebraMap_star_comm, hm_star])
  have hσv : σ v = v :=
    (map_eq_and_map_eq_of_congruence hmv huv hum (by rw [← hιτ, h_tame.map_level])).2
  obtain ⟨Y, hY⟩ := (hL g).1 hg
  obtain ⟨z, z', hz⟩ := exists_aeval_mul_eq_one_and_isRootQuotient_twistedNorm_of_charpoly
    h_tame he hτ_star hc hc_unit hm_star (conjTranspose_mul_one_add_smul_eq_neg h_inj
      (by rw [hmv, huv]) hv_star (mem_unitary_iff_conjTranspose.1 g.property).1 hY)
    (charpoly_map_eq_self_of_map_eq_smul_sub_one h_inj hιτ hσv hY hP)
  refine ⟨_, isNormRoot_map_comp_of_congruence hum hιτ hmv huv hv_star hσv hD hY hz,
    fun γ a hγ ha hγL ↦ ?_⟩
  -- If `γ ∈ L`, then `v • (a - 1)` comes from `O`.
  obtain ⟨Yγ, hYγ⟩ := (hL γ).1 hγL
  have hev (r : O[X]) : aeval (v • ((γ : Matrix n n R) - 1)) r = (aeval Yγ r).map ι := by
    rw [← hYγ, ← ofId_mapMatrix_apply, ← ofId_mapMatrix_apply]
    exact aeval_algHom_apply _ Yγ r
  have hF1 (r : O[X]) : (aeval Yγ (1 + m • r)).map ι = 1 + ι m • (aeval Yγ r).map ι := by
    rw [← ofId_mapMatrix_apply, ← ofId_mapMatrix_apply, map_add, map_one, map_smul, map_add,
      map_one, map_smul, algebraMap_smul]
  have h_inv := (hz (aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one hY
    (by rw [← hγ, aeval_self_charpoly]))).1
  rw [hev, map_mul, Matrix.map_mul, hF1, hF1] at h_inv
  rw [isRootQuotient_iff, map_smul, aeval_map_comp_C_mul_X_sub_one, hev, hF1, star_smul, hu_star,
    mul_smul_comm] at ha
  exact (hL a).2 ⟨_, map_smul_eq_smul_sub_one_of_smul_mul_star_eq hmv huv hm_star h_inv ha⟩

/-- **Matching pairs at a congruence level.** Let `O` be profinite (`TauCeti.IsProfiniteRing O`)
and integrally closed in `R`, let `τ` be tame at the `star`-fixed level `m`, with an element of
trace `1` and fixing some `c` with `c - star c` a unit, and let `ι = algebraMap O R` carry `τ` to
`σ`, which commutes with `star`. Let `ι m * v = ι u`, `ι u * v = v` and `u * m = m`, and let `L`
be the group of unitary `g` such that `v • (g - 1)` has entries in `O`. If `D` contains the units
`1 + ι (m * y)` whose inverse is also of the form `1 + ι (m * y')`, then for every `j`, the
indicator function of `L` and its pull-back along `j` form a matching pair
(`Matrix.IsMatchingPair`, with `u` and `D`). -/
theorem isMatchingPair_indicator_of_congruence [IsProfiniteRing O] [IsIntegrallyClosedIn O R]
    {τ : O →+* O} {p : ℕ} {m e c u : O}
    (h_tame : IsTameAtLevel τ p m) (he : ∑ i ∈ Finset.range p, (τ ^ i) e = 1) (hc : τ c = c)
    (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) (hum : u * m = m) {σ : R →+* R}
    (hσ : ∀ x, σ (star x) = star (σ x))
    (hιτ : ∀ x, algebraMap O R (τ x) = σ (algebraMap O R x)) {v : R}
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    {L : Subgroup (unitary (Matrix n n R))}
    (hL : ∀ g, g ∈ L ↔
      ∃ Y : Matrix n n O, Y.map (algebraMap O R) = v • ((g : Matrix n n R) - 1))
    {D : Subgroup Rˣ}
    (hD : ∀ (y y' : O) (h : (1 + algebraMap O R (m * y)) * (1 + algebraMap O R (m * y')) = 1),
      Units.mkOfMulEqOne _ _ h ∈ D)
    {A V : Type*} [Zero V] [One V] (j : A → unitary (Matrix n n R)) :
    IsMatchingPair hσ p (algebraMap O R u) D j L
      ((L : Set (unitary (Matrix n n R))).indicator (1 : unitary (Matrix n n R) → V) ∘ j)
      ((L : Set (unitary (Matrix n n R))).indicator 1) := by
  classical
  have hL_map (k : unitary (Matrix n n R)) (hk : k ∈ L) : unitaryMap σ hσ k ∈ L :=
    unitaryMap_mem_of_congruence h_tame.map_level hum hιτ hmv huv hL hk
  have hN {δ : unitary (Matrix n n R)} (hδ : δ ∈ L) : (unitaryMap σ hσ).twistedNorm p δ ∈ L :=
    MonoidHom.twistedNorm_mem _ hL_map hδ p
  refine isMatchingPair_iff.2 ⟨fun k hk δ ↦ ?_, ?_⟩
  · -- the indicator of `L` is invariant under twisted conjugation by `L`
    have h : k⁻¹ * δ * unitaryMap σ hσ k ∈ L ↔ δ ∈ L := by
      rw [Subgroup.mul_mem_cancel_right L (hL_map k hk),
        Subgroup.mul_mem_cancel_left L (inv_mem hk)]
    simp only [Set.indicator_apply, SetLike.mem_coe, h, Pi.one_apply]
  -- the polynomial is that of some `g ∈ L`, by the supports
  rintro _ ⟨g, hg_supp, rfl⟩ hP
  have hg : g ∈ L := by
    rcases hg_supp with ⟨x, hx, rfl⟩ | ⟨δ, hδ, rfl⟩
    · exact Set.mem_of_indicator_ne_zero (Function.mem_support.1 hx)
    · exact hN (Set.mem_of_indicator_ne_zero (Function.mem_support.1 hδ))
  obtain ⟨z, hz, hmem⟩ := exists_isNormRoot_and_mem_of_congruence h_tame he hc hc_unit hm_star
    hum hσ hιτ hmv huv hL hD hg hP
  refine ⟨z, hz, fun γ a hγ ha ↦ ⟨fun x hx haγ ↦ ?_, fun δ hδ hδ0 ↦ ?_⟩⟩
  · have h : γ ∈ L ↔ a ∈ L := ⟨hmem γ a hγ ha, fun h ↦ haγ ▸ hN h⟩
    simp only [Function.comp_apply, hx, Set.indicator_apply, SetLike.mem_coe, h, Pi.one_apply]
  · have hδL := Set.mem_of_indicator_ne_zero hδ0
    exact mul_mem (inv_mem (hmem γ a hγ ha (hδ ▸ hN hδL))) hδL

end NormRoot

end Matrix
