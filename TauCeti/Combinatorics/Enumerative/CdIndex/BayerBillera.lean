/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
public import TauCeti.Combinatorics.Enumerative.CdIndex.FlagHSpan
public import TauCeti.Combinatorics.Enumerative.CdIndex.Substitution
public import TauCeti.Order.Grade.PolygonFace
public import TauCeti.Order.PosetJoin.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Combinatorics.Enumerative.CdIndex.Existence
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.PolygonFace
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.PosetJoin
import TauCeti.Data.Finset.Image
import TauCeti.Order.PosetJoin.FlagVector

/-!
# The Bayer–Billera dimension theorem

Encoding the flag h-vector by its ab-index identifies the linear span in rank `n ≥ 1` with
the image under cd-substitution of the words of weight `n - 1` and their linear combinations.
For the reverse inclusion we interpolate one letter at a time. Joining on the left with the
rank-two boolean algebra prefixes `c`. Taking the difference of the joins with the triangle
and the digon prefixes `d`, since the polygon has cd-index `c² + (m - 2)d`.

## Main results

* `TauCeti.abIndex_posetJoin` gives the product formula for joins.
* `TauCeti.abIndex_polygonFace` computes the ab-index of the face poset of an `m`-gon.
* `TauCeti.finrank_span_eulerianFlagHVectors` gives the linear dimension `Nat.fib n`.
* `TauCeti.finrank_direction_affineSpan_eulerianFlagHVectors` gives the affine dimension
  `Nat.fib n - 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Theorem 3.17.2.
* M. M. Bayer and L. J. Billera, *Generalized Dehn–Sommerville relations for polytopes,
  spheres and Eulerian partially ordered sets*, Invent. Math. 79 (1985), 143–157.
-/

public section

namespace TauCeti

open Finset FreeAlgebra
open TauCeti.GradedAlgebra (wordSpan wordSpan_def prod_mem_wordSpan_of_eq)

private theorem abWord_join {M : Type*} [Monoid M] (a b : M) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {S T : Finset ℕ} (hS : S ⊆ Ioo 0 p) (hT : T ⊆ Ioo 0 q) :
    abWord a b (p + q - 1) (S ∪ T.image (· + (p - 1))) =
      abWord a b p S * abWord a b q T := by
  have hi : List.Ico 1 (p + q - 1) =
      List.Ico 1 p ++ (List.Ico 1 q).map (p - 1 + ·) := by
    rw [List.Ico.map_add, show 1 + (p - 1) = p by omega,
      List.Ico.append_consecutive hp (by omega), show q + (p - 1) = p + q - 1 by omega]
  rw [abWord_def, hi, List.map_append, List.prod_append, abWord_def, abWord_def, List.map_map]
  congr 1
  · apply congrArg List.prod
    refine List.map_congr_left fun i hi => ?_
    have hn : i ∉ T.image (· + (p - 1)) := by
      intro h
      obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      have := mem_Ioo.1 (hT hj)
      have := List.Ico.mem.1 hi
      omega
    simp [hn]
  · apply congrArg List.prod
    refine List.map_congr_left fun i hi => ?_
    have hn : i + (p - 1) ∉ S := fun h => by
      have := mem_Ioo.1 (hS h)
      have := List.Ico.mem.1 hi
      omega
    simp [Nat.add_comm (p - 1) i, hn]

/-- The ab-index of the join of two positive-rank posets is the ordered product of their
ab-indices. Only the grading of the second factor needs to start at zero. -/
theorem abIndex_posetJoin (P Q R : Type*) [PartialOrder P] [PartialOrder Q] [OrderTop P]
    [BoundedOrder Q] [Nontrivial P] [Nontrivial Q] [GradeOrder ℕ P] [GradeMinOrder ℕ Q]
    [CommRing R] : abIndex (PosetJoin P Q) R = abIndex P R * abIndex Q R := by
  obtain ⟨x, hx⟩ := exists_ne (⊤ : P)
  have hp := Nat.one_le_of_lt (grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 hx))
  have hq := Nat.one_le_of_lt (grade_strictMono (𝕆 := ℕ) (bot_lt_top (α := Q)))
  set p := grade ℕ (⊤ : P)
  set q := grade ℕ (⊤ : Q)
  have hu : Ioo 0 (p + q - 1) = Ioo 0 p ∪ (Ioo 0 q).image (· + (p - 1)) := by
    ext i
    simp only [mem_union, mem_image, mem_Ioo]
    constructor
    · intro hi
      by_cases h : i < p
      · exact .inl ⟨hi.1, h⟩
      · exact .inr ⟨i - (p - 1), by omega⟩
    · rintro (hi | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Ioo 0 p) ((Ioo 0 q).image (· + (p - 1))) := by
    simp only [disjoint_left, mem_Ioo, mem_image]
    rintro i hi ⟨j, hj, rfl⟩
    omega
  rw [abIndex_def, PosetJoin.grade_top, hu, sum_powerset_union hd, powerset_image,
    abIndex_def, abIndex_def, sum_mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_image (image_injective (add_left_injective (p - 1))).injOn]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hS hT
  rw [PosetJoin.flagH_union_image_add (fun i hi => (mem_Ioo.1 (hS hi)).2)
    (fun h => (mem_Ioo.1 (hT h)).1.false), abWord_join _ _ hp hq hS hT,
    mul_smul, smul_mul_assoc, mul_smul_comm]

/-- The face poset of the polygon with `m ≥ 2` sides has cd-index `c² + (m - 2)d`. -/
theorem abIndex_polygonFace {m : ℕ} [NeZero m] (hm : 2 ≤ m) (R : Type*) [CommRing R] :
    abIndex (PolygonFace m) R =
      cdSubst R (ι R 0 ^ 2 + ((m : R) - 2) • ι R 1) := by
  rw [abIndex_def, PolygonFace.grade_top,
    show (Ioo 0 3).powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [flagH_empty, PolygonFace.flagH_singleton_one, PolygonFace.flagH_singleton_two,
    PolygonFace.flagH_pair_one_two hm, map_add, map_pow, cdSubst_ι_zero, map_smul,
    cdSubst_ι_one]
  let a := ι R (0 : Fin 2)
  let b := ι R (1 : Fin 2)
  have hw (S : Finset ℕ) : abWord a b 3 S =
      (if 1 ∈ S then b else a) * (if 2 ∈ S then b else a) := by
    simp [abWord_def, List.Ico, List.range'_succ]
  rw [hw, hw, hw, hw]
  simp only [notMem_empty, mem_singleton, mem_insert, ↓reduceIte, true_or, or_true,
    one_smul, sub_smul, Nat.cast_smul_eq_nsmul, two_smul,
    smul_add, nsmul_eq_mul, a, b]
  noncomm_ring
  ac_rfl

private def letters (n : ℕ) (S : Finset ℕ) : FreeMonoid (Fin 2) :=
  FreeMonoid.ofList ((List.Ico 1 n).map fun i => if i ∈ S then 1 else 0)

private noncomputable def encode (n : ℕ) : (Finset ℕ → ℚ) →ₗ[ℚ] FreeAlgebra ℚ (Fin 2) :=
  ∑ S ∈ (Ioo 0 n).powerset,
    (LinearMap.proj S).smulRight (basisFreeMonoid ℚ (Fin 2) (letters n S))

private theorem encode_apply (n : ℕ) (v : Finset ℕ → ℚ) :
    encode n v = ∑ S ∈ (Ioo 0 n).powerset,
      v S • (basisFreeMonoid ℚ (Fin 2) (letters n S)) := by
  simp only [encode, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

private theorem encode_flagH (P : Type*) [PartialOrder P] [OrderTop P] [GradeOrder ℕ P] :
    encode (grade ℕ (⊤ : P))
      (fun S => if S ⊆ Ioo 0 (grade ℕ (⊤ : P)) then (flagH P S : ℚ) else 0) =
        abIndex P ℚ := by
  rw [encode_apply, abIndex_def]
  refine sum_congr rfl fun S hS => ?_
  simp only [ite_eq_left (mem_powerset.1 hS), Int.cast_smul_eq_zsmul, basisFreeMonoid_apply,
    letters, List.map_map, Function.comp_def, apply_ite, abWord_def]

private theorem decode_encode {n : ℕ} {v : Finset ℕ → ℚ}
    (hv : v ∈ Submodule.span ℚ (eulerianFlagHVectors n)) (S : Finset ℕ) :
    (if S ⊆ Ioo 0 n then (basisFreeMonoid ℚ (Fin 2)).coord (letters n S) (encode n v)
      else 0) = v S := by
  split_ifs with hS
  · rw [encode_apply, map_sum, sum_eq_single_of_mem S (mem_powerset.2 hS)]
    · simp [-basisFreeMonoid_apply]
    intro T hT hne
    have h : letters n T ≠ letters n S := by
      intro he
      apply hne
      ext i
      by_cases hi : i ∈ Ioo 0 n
      · have he' := congrArg FreeMonoid.toList he
        simp only [letters, FreeMonoid.toList_ofList, List.map_inj_left] at he'
        specialize he' i (List.Ico.mem.2 (mem_Ioo.1 hi))
        split_ifs at he' <;> simp_all
      · exact iff_of_false (fun h => hi (mem_powerset.1 hT h)) (fun h => hi (hS h))
    simp [-basisFreeMonoid_apply, Ne.symm h]
  · induction hv using Submodule.span_induction with
    | mem v hv => exact (apply_eq_zero_of_mem_eulerianFlagHVectors hv hS).symm
    | zero => rfl
    | add x y _ _ hx hy => simp [← hx, ← hy]
    | smul a x _ hx => simp [← hx]

private noncomputable def indexSpan (n : ℕ) : Submodule ℚ (FreeAlgebra ℚ (Fin 2)) :=
  (Submodule.span ℚ (eulerianFlagHVectors n)).map (encode n)

private theorem indexSpan_le (n : ℕ) :
    indexSpan n ≤ (cdSubst ℚ).toLinearMap.range ⊓ wordSpan ℚ (ι ℚ) (fun _ => 1) (n - 1) := by
  rw [indexSpan, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  constructor
  · obtain ⟨P, _, _, _, _, _, _, hP, rfl, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
    rw [encode_flagH]
    have hle : Algebra.adjoin ℚ {ι ℚ (0 : Fin 2) + ι ℚ 1,
        ι ℚ 0 * ι ℚ 1 + ι ℚ 1 * ι ℚ 0} ≤ (cdSubst ℚ).range := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | h)
      · exact ⟨ι ℚ 0, cdSubst_ι_zero ℚ⟩
      · rw [Set.mem_singleton_iff] at h
        exact ⟨ι ℚ 1, (cdSubst_ι_one ℚ).trans h.symm⟩
    exact hle (abIndex_mem_adjoin (by norm_num) (fun _ _ h => hP.mu_eq ℤ h))
  · rw [encode_apply]
    refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
    rw [basisFreeMonoid_apply]
    apply prod_mem_wordSpan_of_eq
    simp [letters, Function.comp_def]

private theorem abIndex_mem_indexSpan {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] [LocallyFiniteOrder P] [DecidableEq P] (hP : IsEulerian P) :
    abIndex P ℚ ∈ indexSpan (grade ℕ (⊤ : P)) :=
  ⟨_, Submodule.subset_span (flagH_mem_eulerianFlagHVectors hP), encode_flagH P⟩

private theorem prepend {P : Type*} [PartialOrder P] [BoundedOrder P] [Nontrivial P]
    [GradeMinOrder ℕ P] [LocallyFiniteOrder P] [DecidableEq P] (hP : IsEulerian P)
    {n : ℕ} {f : FreeAlgebra ℚ (Fin 2)} (hf : f ∈ indexSpan (n + 1)) :
    abIndex P ℚ * f ∈ indexSpan (grade ℕ (⊤ : P) + n) := by
  rw [indexSpan, Submodule.map_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨Q, _, _, _, _, _, _, hQ, hr, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
    have : Nontrivial Q := by
      refine ⟨⊥, ⊤, fun h => ?_⟩
      rw [← h, grade_bot] at hr
      exact Nat.zero_ne_add_one n hr
    have hj : IsEulerian (PosetJoin P Q) :=
      isEulerian_def.2 fun _ _ h => PosetJoin.mu_eq_neg_one_pow
        (fun _ _ h => hP.mu_eq ℤ h) (fun _ _ h => hQ.mu_eq ℤ h) h
    have hm := abIndex_mem_indexSpan hj
    rw [PosetJoin.grade_top, hr, Nat.add_succ, Nat.succ_sub_one, abIndex_posetJoin] at hm
    rw [← hr, encode_flagH]
    exact hm
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private theorem prepend_c {n : ℕ} {f : FreeAlgebra ℚ (Fin 2)} (hf : f ∈ indexSpan (n + 1)) :
    cdSubst ℚ (ι ℚ 0) * f ∈ indexSpan (n + 2) := by
  have hP := isEulerian_finset (Fin 2)
  have h := prepend hP hf
  have hv := flagH_mem_eulerianFlagHVectors hP
  have hr : grade ℕ (⊤ : Finset (Fin 2)) = 2 := by simp [Finset.grade_eq]
  rw [← encode_flagH, hr, add_comm 2] at h
  rw [hr, eulerianFlagHVectors_of_le_two le_rfl, Set.mem_singleton_iff] at hv
  rw [hv] at h
  rw [encode_apply, show (Ioo 0 2).powerset = ({∅, {1}} : Finset (Finset ℕ)) by decide,
    sum_insert (by decide), sum_singleton] at h
  simpa [letters, List.Ico, List.range'_succ] using h

private theorem prepend_d {n : ℕ} {f : FreeAlgebra ℚ (Fin 2)} (hf : f ∈ indexSpan (n + 1)) :
    cdSubst ℚ (ι ℚ 1) * f ∈ indexSpan (n + 3) := by
  have h := sub_mem (prepend (PolygonFace.isEulerian (m := 3) (by decide)) hf)
    (prepend (PolygonFace.isEulerian (m := 2) le_rfl) hf)
  rw [PolygonFace.grade_top, add_comm 3, abIndex_polygonFace (by decide),
    abIndex_polygonFace le_rfl, ← sub_mul, ← map_sub] at h
  norm_num at h
  simpa using h

private theorem cdWord_mem (l : List (Fin 2)) :
    cdSubst ℚ (l.map (ι ℚ)).prod ∈ indexSpan ((l.map ![1, 2]).sum + 1) := by
  induction l with
  | nil =>
    have h := abIndex_mem_indexSpan (isEulerian_finset (Fin 1))
    rw [abIndex_def, Finset.grade_eq, Finset.top_eq_univ, card_univ, Fintype.card_fin] at h
    simpa [show Ioo 0 1 = (∅ : Finset ℕ) by decide] using h
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons]
    rw [add_comm (![1, 2] i)]
    fin_cases i
    · exact prepend_c ih
    · exact prepend_d ih

private theorem indexSpan_eq (n : ℕ) :
    indexSpan (n + 1) =
      (cdSubst ℚ).toLinearMap.range ⊓ wordSpan ℚ (ι ℚ) (fun _ => 1) n := by
  refine le_antisymm (indexSpan_le (n + 1)) ?_
  rw [← map_cdSubst_wordSpan, wordSpan_def, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, rfl, rfl⟩, rfl⟩
  exact cdWord_mem l

/-- **Bayer–Billera, linear dimension.** The flag h-vectors of Eulerian posets of positive
rank `n` span a rational vector space of dimension `Nat.fib n`. -/
theorem finrank_span_eulerianFlagHVectors {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℚ (Submodule.span ℚ (eulerianFlagHVectors n)) = Nat.fib n := by
  let V := Submodule.span ℚ (eulerianFlagHVectors n)
  have hi : Function.Injective ((encode n).comp V.subtype) := by
    intro x y h
    change encode n x.val = encode n y.val at h
    apply Subtype.ext
    funext S
    rw [← decode_encode x.property S, ← decode_encode y.property S, h]
  rw [(LinearEquiv.ofInjective _ hi).finrank_eq, LinearMap.range_comp, Submodule.range_subtype]
  change Module.finrank ℚ (indexSpan n) = _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [indexSpan_eq, finrank_range_cdSubst_inf_wordSpan]

/-- **Bayer–Billera, affine dimension.** The affine span of the flag h-vectors of Eulerian
posets of positive rank `n` has dimension `Nat.fib n - 1` over the rationals. -/
theorem finrank_direction_affineSpan_eulerianFlagHVectors {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℚ (affineSpan ℚ (eulerianFlagHVectors n)).direction = Nat.fib n - 1 := by
  rw [← finrank_span_eulerianFlagHVectors hn,
    finrank_span_eulerianFlagHVectors_eq_finrank_direction_add_one, Nat.add_sub_cancel]

end TauCeti
