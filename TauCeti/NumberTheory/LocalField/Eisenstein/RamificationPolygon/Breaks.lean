/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Rams
public import TauCeti.NumberTheory.LocalField.Herbrand.Embeddings
public import TauCeti.NumberTheory.LocalField.Herbrand.TransitionFunction
import TauCeti.Data.Multiset.Count.LE
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing
import TauCeti.RingTheory.Polynomial.Eisenstein.Minpoly

/-!
# Ramification polygon slopes and lower ramification orbits

For an Eisenstein generator of `L/K` in a Galois overfield `M/K`, the lower ramification
orbits count the roots of the ramification polynomial at each valuation threshold. The
threshold is obtained from the lower parameter of `M/K` by the Herbrand function of `M/L`.
The zero root corresponds to the inclusion `L → M` and contributes one to the orbit size.

Combined with the slope dictionary of `Rams.lean`, the count identifies the rams with the lower
breaks of `L/K`. Writing `G_i` for the lower ramification groups of `M/K` and `H = Gal(M/L)`, the
rams are the values `φ_{M/L}(i)` at the integers `i ≥ 1`, the value at `i` repeated
`log_p [G_i H : G_{i + 1} H]` times. The Artin slopes of `L/K` are `φ_{M/K}(i) + 1` with the same
multiplicities, so the ram `r_k` and the Swan slope `s_k` correspond under the Herbrand function
`φ_{L/K} = φ_{M/K} ∘ ψ_{M/L}` of `L/K`.

## Main results

* `Polynomial.IsEisensteinAt.one_add_card_filter_newtonSlopes_eq_relIndex`: the polygon-to-break
  count.
* `TauCeti.map_rams_eq_flatMap_herbrand`: the rams are the positive lower breaks of `L/K`, namely
  the values `φ_{M/L}(i)` at the lower indices `i` of `M/K` with `G_i H ≠ G_{i + 1} H`, with
  multiplicity `log_p [G_i H : G_{i + 1} H]`.
* `TauCeti.artinSlopeList_eq_map_rams`: the Artin slopes of `L/K` are `φ_{M/K}(ψ_{M/L}(r_k)) + 1`.
* `Polynomial.IsEisensteinAt.rams_eq_map_slopeRam`: conversely, the rams are computed from the
  Swan slopes and the tame ramification index by `r_k - r_{k-1} = ε p ^ (k - 1) (s_k - s_{k-1})`.

## References

* C. Greve and S. Pauli, *Ramification polygons, splitting fields, and Galois groups of Eisenstein
  polynomials*, author preprint, §4, p. 5, for the Galois case.
* P. Deligne, *Les corps locaux de caractéristique p, limites de corps locaux de caractéristique 0*,
  in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, Appendix, §A.6.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3, for the Herbrand functions.
-/

public section

noncomputable section

open Polynomial ValuativeRel IsLocalRing IntermediateField TauCeti.LocalFieldsRamification

namespace TauCeti

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K L] [ValuativeExtension K M] [ValuativeExtension L M]
  [IsGalois K M]

open scoped Classical in
/-- **Polygon-to-break count.** For `t ≥ -1`, count the finite Newton slopes of the ramification
polynomial at the chosen Eisenstein root that are at most `-φ_{M/L}(t)`, using the additive
valuation on `L` giving a uniformizer value one. This count with multiplicity, plus one for the
zero root, is the size `[G_t : G_t ∩ Gal(M/L)]` of the orbit of the inclusion under the lower
ramification group `G_t` of `M/K`. -/
theorem _root_.Polynomial.IsEisensteinAt.one_add_card_filter_newtonSlopes_eq_relIndex
    {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (t : RamificationIndexDomain) :
    letI : Module.Finite K M := finite_of_valuativeExtension K M
    letI : Module.Finite L M := finite_of_valuativeExtension L M
    letI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    1 + (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
      (valuation L).normalizedRealAddVal).filter fun s ↦ s ≤ -(herbrand L M t : ℝ)).card =
      (embeddingSubgroup K L M).relIndex (lowerRamificationGroupReal K M t) := by
  let _ : Module.Finite K M := finite_of_valuativeExtension K M
  let _ : Module.Finite L M := finite_of_valuativeExtension L M
  let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : Module.Finite K L := finite_of_valuativeExtension K L
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  obtain ⟨hα, hroot', -, -, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  let y : 𝒪[L] := ⟨α, hα⟩
  have hy : Algebra.adjoin 𝒪[K] {y} = ⊤ :=
    algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top hφ hroot' hgen
  have hassoc : Associated (minpoly K α) (φ.map (algebraMap 𝒪[K] K)) := by
    simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
      hφ.associated_map_minpoly_of_isFractionRing (K := K) (L := L)
        (ξ := y) hφ.isUnit_leadingCoeff hroot'
  have hmin := (IsScalarTower.toAlgHom K L M).splits_map_minpoly α
  have hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits :=
    hmin.of_dvd (map_monic_ne_zero (minpoly.monic (Algebra.IsIntegral.isIntegral α)))
      (associated_map_map (algebraMap K M) hassoc).dvd'
  rw [newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks hφ hroot hgen hsplit,
    Multiset.filter_map, Multiset.card_map]
  simpa only [Function.comp_apply, neg_le_neg_iff] using
    one_add_card_filter_conjugateBreaks_eq_relIndex (M := M) hy t

/-! ### Rams as lower breaks -/

/-- For `t > 0`, `p ^ #{k | φ_{M/L}(t) ≤ r_k} = [G_t : G_t ∩ Gal(M/L)]`. -/
private theorem pow_countP_rams_eq_relIndex [Module.Finite K M] [Module.Finite L M]
    [IsGalois L M] {φ : 𝒪[K][X]} (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {t : RamificationIndexDomain} (ht : (0 : ℝ) < t) :
    ringChar 𝓀[K] ^ (rams (φ.map (algebraMap 𝒪[K] K)) α).countP
        (fun r : ℚ ↦ (herbrand L M t : ℝ) ≤ r) =
      (embeddingSubgroup K L M).relIndex (lowerRamificationGroupReal K M t) := by
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  have hpos := (coe_herbrand_pos_iff L M).2 ht
  have h := hφ.one_add_card_filter_newtonSlopes_eq_relIndex (M := M) hroot hgen t
  rw [card_filter_newtonSlopes_ramificationPolynomial_le_neg hφ hroot hgen hpos] at h
  have := Nat.one_le_pow (rams (φ.map (algebraMap 𝒪[K] K)) α |>.countP
    (fun r : ℚ ↦ (herbrand L M t : ℝ) ≤ r)) _ (CharP.prime_ringChar 𝓀[K]).pos
  omega

/-- For `x > 0`, the rams at least `x` are as many as the values `φ_{M/L}(i)` at least `x`, the
value at `i` counted `log_p [G_i H : G_{i + 1} H]` times: both counts are
`log_p [G_t : G_t ∩ H]` for `x = φ_{M/L}(t)`. -/
private theorem countP_map_rams_eq_countP_flatMap_herbrand [Module.Finite K M] [Module.Finite L M]
    [IsGalois L M] {φ : 𝒪[K][X]} (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {x : ℝ} (hx0 : 0 < x) :
    ((rams (φ.map (algebraMap 𝒪[K] K)) α).map ((↑) : ℚ → ℝ)).countP (x ≤ ·) =
      ((List.range (largestLowerJump K M).toNat).flatMap fun j ↦
        List.replicate
          (Nat.log (ringChar 𝓀[K])
            ((lowerRamificationGroup K M ((j + 2 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M).relIndex
              (lowerRamificationGroup K M ((j + 1 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M)))
          (herbrand L M ⟨((j + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (j + 1)⟩ :
            ℝ)).countP (x ≤ ·) := by
  -- Read `x = φ_{M/L}(t)` in the lower numbering `t` of `M/K`, with `t ∈ (n - 1, n]`.
  set t := inverseHerbrand L M ⟨x, by simp only [Set.mem_Ici]; linarith⟩
  have hxt : (herbrand L M t : ℝ) = x := by simp [t]
  have ht0 : (0 : ℝ) < t := (coe_inverseHerbrand_pos_iff L M).2 hx0
  set n := ⌈(t : ℝ)⌉₊
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht0).ne'
  have hpow := pow_countP_rams_eq_relIndex (M := M) hφ hroot hgen ht0
  rw [hxt, lowerRamificationGroupReal_eq_of_sub_one_lt_of_le K M (i := ((n - 1 + 1 : ℕ) : ℤ))
      (by push_cast [Nat.sub_add_cancel hn]; linarith [Nat.ceil_lt_add_one ht0.le])
      (by push_cast [Nat.sub_add_cancel hn]; exact Nat.le_ceil _),
    relIndex_embeddingSubgroup_lowerRamificationGroup_succ] at hpow
  rw [List.countP_map]
  simp only [Function.comp_def]
  rw [Nat.pow_right_injective (CharP.prime_ringChar 𝓀[K]).two_le hpow, List.countP_flatMap,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, List.countP_replicate, decide_eq_true_eq]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  -- `x ≤ φ_{M/L}(j + 1)` exactly when `t ≤ j + 1`, that is, when `n - 1 ≤ j`.
  have hceil : n ≤ j + 1 ↔ (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.ceil_le
  have hle : x ≤ (herbrand L M ⟨((j + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (j + 1)⟩ :
      ℝ) ↔ n - 1 ≤ j := by
    rw [← hxt, Subtype.coe_le_coe, (herbrand_strictMono L M).le_iff_le, ← Subtype.coe_le_coe,
      Subtype.coe_mk, ← hceil]
    omega
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, hle]
  omega

/-- **Rams are the lower breaks of `L/K`.** Let `φ` be an Eisenstein polynomial with a root `α`
generating `L/K`, and `M/K` a finite Galois extension containing `L`, with `G_i` the lower
ramification groups of `M/K` and `H = Gal(M/L)`. The rams of `(φ, α)` are the values
`φ_{M/L}(i)` of the Herbrand function of `M/L` at the integers `1 ≤ i ≤ largestLowerJump K M`, the
value at `i` listed `log_p [G_i H : G_{i + 1} H]` times. The values that occur are those at the
`i` with `G_i H ≠ G_{i + 1} H`: the positive lower breaks of `L/K` in its lower numbering
`ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}`. The list `artinSlopeList K L M` lists `φ_{M/K}(i) + 1` with the
same multiplicities. -/
theorem map_rams_eq_flatMap_herbrand {φ : 𝒪[K][X]} (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    letI : Module.Finite K M := finite_of_valuativeExtension K M
    letI : Module.Finite L M := finite_of_valuativeExtension L M
    letI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    (rams (φ.map (algebraMap 𝒪[K] K)) α).map ((↑) : ℚ → ℝ) =
      (List.range (largestLowerJump K M).toNat).flatMap fun j ↦
        List.replicate
          (Nat.log (ringChar 𝓀[K])
            ((lowerRamificationGroup K M ((j + 2 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M).relIndex
              (lowerRamificationGroup K M ((j + 1 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M)))
          (herbrand L M ⟨((j + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (j + 1)⟩ :
            ℝ) := by
  let _ : Module.Finite K M := finite_of_valuativeExtension K M
  let _ : Module.Finite L M := finite_of_valuativeExtension L M
  let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  set b : ℕ → ℝ := fun j ↦
    (herbrand L M ⟨((j + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (j + 1)⟩ : ℝ)
  have hb_mono : StrictMono b := fun i j hij ↦ Subtype.coe_lt_coe.2 (herbrand_strictMono L M
    (Subtype.mk_lt_mk.2 (by exact_mod_cast Nat.add_lt_add_right hij 1)))
  have hb_pos (j : ℕ) : 0 < b j := (coe_herbrand_pos_iff L M).2 (by positivity)
  -- Both lists are sorted, and every entry is positive, so the counts above each `x > 0` match.
  refine List.Perm.eq_of_pairwise'
    (List.pairwise_map.2 ((sortedLE_rams hφ hroot hgen).pairwise.imp fun h ↦ Rat.cast_le.2 h))
    (List.pairwise_flatMap.2 ⟨fun _ _ ↦ List.pairwise_replicate.2 (Or.inr le_rfl),
      List.Pairwise.imp (R := (· < ·)) (fun {i j} hij _ hx _ hy ↦ ?_) List.pairwise_lt_range⟩) ?_
  · rw [(List.mem_replicate.1 hx).2, (List.mem_replicate.1 hy).2]
    exact (hb_mono hij).le
  rw [← Multiset.coe_eq_coe]
  refine Multiset.eq_of_forall_mem_countP_ge_eq fun x hx ↦ ?_
  rw [Multiset.coe_countP, Multiset.coe_countP]
  refine countP_map_rams_eq_countP_flatMap_herbrand hφ hroot hgen ?_
  rcases Multiset.mem_add.1 hx with hx | hx
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact_mod_cast pos_of_mem_rams hφ hroot hgen hr
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 (Multiset.mem_coe.1 hx)
    exact (List.mem_replicate.1 hj).2 ▸ hb_pos j

/-- **Artin slopes from rams.** For an Eisenstein polynomial `φ` with a root `α` generating `L/K`
and a finite Galois `M/K` containing `L`, the Artin slopes of `L/K` are `φ_{M/K}(ψ_{M/L}(r_k)) + 1`
for the rams `r_k` of `(φ, α)`, in order. Thus the Swan slope is `s_k = φ_{L/K}(r_k)`, where
`φ_{L/K} = φ_{M/K} ∘ ψ_{M/L}`. -/
theorem artinSlopeList_eq_map_rams {φ : 𝒪[K][X]} (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    letI : Module.Finite K M := finite_of_valuativeExtension K M
    letI : Module.Finite L M := finite_of_valuativeExtension L M
    artinSlopeList K L M = (rams (φ.map (algebraMap 𝒪[K] K)) α).map fun r : ℚ ↦
      TauCeti.IsLocalRing.herbrandFun (M ≃ₐ[K] M) 𝒪[M]
        (TauCeti.IsLocalRing.inverseHerbrandFun (M ≃ₐ[L] M) 𝒪[M] r) + 1 := by
  let _ : Module.Finite K M := finite_of_valuativeExtension K M
  let _ : Module.Finite L M := finite_of_valuativeExtension L M
  let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have h := congrArg (List.map fun y : ℝ ↦ TauCeti.IsLocalRing.herbrandFun (M ≃ₐ[K] M) 𝒪[M]
      (TauCeti.IsLocalRing.inverseHerbrandFun (M ≃ₐ[L] M) 𝒪[M] y) + 1)
    (map_rams_eq_flatMap_herbrand (M := M) hφ hroot hgen)
  rw [List.map_map, List.map_flatMap] at h
  rw [artinSlopeList_def]
  refine Eq.trans (congrArg (List.flatMap · _) (_root_.funext fun j ↦ ?_)) h.symm
  rw [List.map_replicate, ← coe_inverseHerbrand_eq_inverseHerbrandFun, inverseHerbrand_herbrand,
    ← coe_herbrand_eq_herbrandFun]

omit [ValuativeExtension L M] in
/-- **Rams from Swan slopes.** For an Eisenstein polynomial `φ` with a root `α` generating `L/K`,
the rams of `(φ, α)`, read off the ramification polygon, are the rams `TauCeti.slopeRam` of the
Swan slopes of `L/K`: `r_k = r_{k-1} + ε p ^ (k - 1) (s_k - s_{k-1})` for `1 ≤ k ≤ w(L/K)`, with
`r_0 = s_0 = 0` and `ε` the tame ramification index. -/
theorem _root_.Polynomial.IsEisensteinAt.rams_eq_map_slopeRam [Module.Finite K M] {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    rams (φ.map (algebraMap 𝒪[K] K)) α =
      (List.range (wildRamificationExponent K L)).map fun k ↦
        slopeRam (ringChar 𝓀[K]) (tameRamificationIndex K L) (swanSlope K L M) (k + 1) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  have : ValuativeExtension L M := .of_isScalarTower (K := K)
  let _ : Module.Finite L M := finite_of_valuativeExtension L M
  let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L M
  have hslopes := artinSlopeList_eq_map_rams (M := M) hφ hroot hgen
  have hlen : (rams (φ.map (algebraMap 𝒪[K] K)) α).length = wildRamificationExponent K L := by
    rw [← length_artinSlopeList K L M, hslopes, List.length_map]
  refine List.ext_getElem (by simp [hlen]) fun k hk _ ↦ ?_
  -- `s_{k+1} = φ_{L/K}(r)` for the ram `r` of index `k`, so `r = ψ_{L/K}(s_{k+1})`.
  set r := (rams (φ.map (algebraMap 𝒪[K] K)) α)[k]
  have hr : 0 < r := pos_of_mem_rams hφ hroot hgen (List.getElem_mem hk)
  let v : RamificationIndexDomain :=
    ⟨r, Set.mem_Ici.2 (by linarith [Rat.cast_pos (K := ℝ).2 hr])⟩
  have hv : (herbrand K M (inverseHerbrand L M v) : ℝ) = swanSlope K L M (k + 1) := by
    have h := getElem_artinSlopeList K L M (k := k) (by simpa [hlen] using hk)
    simp only [hslopes, List.getElem_map] at h
    rw [coe_herbrand_eq_herbrandFun, coe_inverseHerbrand_eq_inverseHerbrandFun]
    exact add_right_cancel h
  have h := coe_herbrand_inverseHerbrand_swanSlope K L M (k := k + 1) (hlen ▸ hk) hv
  rw [inverseHerbrand_herbrand, herbrand_inverseHerbrand] at h
  rw [List.getElem_map, List.getElem_range]
  exact Rat.cast_injective (α := ℝ) h

end TauCeti
