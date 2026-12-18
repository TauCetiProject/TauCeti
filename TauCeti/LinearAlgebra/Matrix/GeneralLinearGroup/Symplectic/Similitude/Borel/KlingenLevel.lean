/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Iwasawa
-- Non-public, used only in the proofs: the symplectic group is transitive on basis vectors.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi

/-!
# Double cosets of the Borel subgroup and the Klingen level

Let `f : R →+* F` be a local homomorphism from a commutative ring to a field, `B` the Borel subgroup
of `GSp(l ⊕ l)` (`TauCeti.GSp.borel`) and `Π(f) ⊆ GSp(l ⊕ l, R)` the Klingen level at `i : l`
(`TauCeti.GSp.klingenLevel`), the similitudes whose reduction along `f` stabilises the line of
`e_i`. A double coset in `B(R) \ GSp(l ⊕ l, R) / Π(f)` is determined by the reduction of the `i`-th
column of its elements: it records the last coordinate, in flag order, at which this reduction is
nonzero (`TauCeti.GSp.mk_borel_klingenLevel_eq_iff`). So there are `2g` double cosets, `g` the
number of elements of `l`, one for each standard basis vector, and `w` represents the one of `e_j`
when `w e_i = e_j`.

When `R = 𝒪` is a valuation ring with field of fractions `K`, the Iwasawa decomposition
`GSp(K) = B(K) · GSp(𝒪)` gives the same representatives for `B(K) \ GSp(l ⊕ l, K) / Π(f)`. For
`GSp₄(ℚ_p)` and the Klingen parahoric subgroup there are four double cosets.

## Main results

* `TauCeti.GSp.mk_borel_klingenLevel_eq_iff`: the double coset of a similitude `γ` in terms of the
  reduction of its `i`-th column.
* `TauCeti.GSp.bijective_mk_borel_klingenLevel`: representatives of the double cosets over `R`.
* `TauCeti.GSp.bijective_mk_borel_map_klingenLevel`: representatives of the double cosets over `K`,
  and `TauCeti.GSp.exists_bijective_mk_borel_map_klingenLevel`: such representatives exist.
* `TauCeti.GSp.natCard_doubleCosetQuotient_borel_map_klingenLevel`: over `K` there are `2g` double
  cosets, and `TauCeti.GSp.finite_doubleCosetQuotient_range_borel_klingenLevel` records that they
  are finitely many.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, §5.1.4 and Proposition 5.1.5.1.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

variable {l : Type*} [Fintype l] [LinearOrder l]

section Integral

variable {R F : Type*} [CommRing R] [Field F] {f : R →+* F} [IsLocalHom f] {i : l}

/-- **The double cosets of the Borel subgroup and the Klingen level.** Let `f : R →+* F` be a local
homomorphism to a field and let `w` carry `e_i` to `e_j`. A similitude `γ` lies in the double coset
of `w` exactly when `j` is the last index, in flag order, at which the `i`-th column of `γ` has
nonzero reduction along `f`. -/
theorem mk_borel_klingenLevel_eq_iff {j : l ⊕ l} {w γ : GSp l R}
    (hw : ((w : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1) :
    DoubleCoset.mk (borel l R) (klingenLevel l f i) w =
        DoubleCoset.mk (borel l R) (klingenLevel l f i) γ ↔
      f (((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) j (Sum.inl i)) ≠ 0 ∧
        ∀ m, flagRank l j < flagRank l m →
          f (((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) m (Sum.inl i)) = 0 := by
  -- For every `b`, the `i`-th column of `b w` is the `j`-th column of `b`.
  have hbw (b : GSp l R) : (((b * w : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ
      Pi.single (Sum.inl i) 1 = ((b : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ
        Pi.single j 1 := by
    rw [← hw, mulVec_mulVec, Subgroup.coe_mul, Units.val_mul]
  refine DoubleCoset.eq.trans ⟨?_, fun ⟨hj, hlast⟩ ↦ ?_⟩
  · rintro ⟨b, hb, k, hk, rfl⟩
    -- The `i`-th column of `b w k` reduces to a nonzero multiple of the `j`-th column of `b`.
    have hk' : GeneralLinearGroup.map f (k : GL (l ⊕ l) R) ∈ lineStabilizer F (Sum.inl i) :=
      mem_lineStabilizer_iff.2 (by simpa using mem_klingenLevel_iff.1 hk)
    have hcol (m) : f ((((b * w * k : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) m
        (Sum.inl i)) = f (((b : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) m j) *
          f (((k : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inl i) (Sum.inl i)) := by
      have h := congrFun (hbw b) m
      rw [mulVec_single_one, mulVec_single_one, col_apply, col_apply] at h
      rw [← h]
      simpa only [← map_mul, ← Subgroup.coe_mul, GeneralLinearGroup.map_apply] using
        coe_mul_apply_of_mem_lineStabilizer (GeneralLinearGroup.map f (b * w : GSp l R)) hk' m
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [hcol]
      exact mul_ne_zero ((isUnit_apply_self_of_mem_borel hb j).map f).ne_zero
        (by simpa using apply_self_ne_zero_of_mem_lineStabilizer hk')
    · rw [hcol, mem_borel_iff_blockTriangular.1 hb hm, map_zero, zero_mul]
  · -- Truncating the `i`-th column of `γ` after `j` does not change its reduction.
    let x (m : l ⊕ l) : R := if flagRank l j < flagRank l m then 0 else
      ((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) m (Sum.inl i)
    have hx (m) : f (x m) = f (((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) m (Sum.inl i)) := by
      by_cases hm : flagRank l j < flagRank l m
      · simp [x, hm, hlast m hm]
      · simp [x, hm]
    obtain ⟨b, hb, hbx⟩ := exists_mem_borel_mulVec_single_eq_iff (x := x) (j := j).2
      ⟨(isUnit_iff_ne_zero.2 ((hx j).trans_ne hj)).of_map f, fun m hm ↦ by simp [x, hm]⟩
    refine ⟨b, hb, (b * w)⁻¹ * γ, mem_klingenLevel_iff.2 fun m hm ↦ ?_, by group⟩
    -- Modulo `ker f`, the `i`-th column of `(b w)⁻¹ γ` is that of `(b w)⁻¹ b w = 1`.
    set N := (((b * w)⁻¹ : GSp l R) : GL (l ⊕ l) R)
    calc f (((N * γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) m (Sum.inl i))
        = f (((N : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ x) m) := by
          simp only [Units.val_mul, Matrix.mul_apply, mulVec, dotProduct, map_sum, map_mul, hx]
      _ = f (Pi.single (M := fun _ ↦ R) (Sum.inl i) 1 m) := by
          -- `x` is the `i`-th column of `b w`, and `(b w)⁻¹ (b w) = 1`
          rw [← hbx, ← hbw, mulVec_mulVec]
          rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one,
            one_mulVec]
      _ = 0 := by rw [Pi.single_eq_of_ne hm, map_zero]

/-- **Representatives of `B(R) \ GSp(l ⊕ l, R) / Π(f)`**, for a local homomorphism `f` from `R` to
a field: matrices `w j` that carry `e_i` to the basis vectors `e_j`, one for each `j`. -/
theorem bijective_mk_borel_klingenLevel {w : l ⊕ l → GSp l R}
    (hw : ∀ j, ((w j : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1) :
    Function.Bijective fun j ↦ DoubleCoset.mk (borel l R) (klingenLevel l f i) (w j) := by
  refine ⟨fun j j' h ↦ ?_, fun q ↦ q.inductionOn fun γ ↦ ?_⟩
  · -- The `i`-th column of `w j'` is `e_{j'}`, so its entry at `j` vanishes unless `j = j'`.
    have hj := ((mk_borel_klingenLevel_eq_iff (hw j)).1 h).1
    have hcol := congrFun (hw j') j
    rw [mulVec_single_one, col_apply] at hcol
    by_contra hne
    simp [hcol, hne] at hj
  · -- The `i`-th column of `γ` has nonzero reduction, because `γ` is invertible.
    obtain ⟨j, hj, hmax⟩ := Set.exists_max_image
      {j | f (((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) j (Sum.inl i)) ≠ 0} (flagRank l)
      (Set.toFinite _) <| by
        by_contra! h
        refine (GeneralLinearGroup.map f (γ : GL (l ⊕ l) R)).det_ne_zero
          (det_eq_zero_of_column_eq_zero (Sum.inl i) fun j ↦ ?_)
        simpa using (Set.eq_empty_iff_forall_notMem.1 h) j
    exact ⟨j, (mk_borel_klingenLevel_eq_iff (hw j)).2
      ⟨hj, fun m hm ↦ by_contra fun h ↦ (hmax m h).not_gt hm⟩⟩

end Integral

section ValuationRing

variable {𝒪 K F : Type*} [CommRing 𝒪] [IsDomain 𝒪] [ValuationRing 𝒪] [Field K] [Algebra 𝒪 K]
  [IsFractionRing 𝒪 K] [Field F]

/-- **Representatives of `B(K) \ GSp(l ⊕ l, K) / Π(f)`**, for a valuation ring `𝒪` with field of
fractions `K` and a local homomorphism `f` from `𝒪` to a field: matrices `w j` over `𝒪` that carry
`e_i` to the basis vectors `e_j`, one for each `j`. -/
theorem bijective_mk_borel_map_klingenLevel (f : 𝒪 →+* F) [IsLocalHom f] {i : l}
    {w : l ⊕ l → GSp l 𝒪}
    (hw : ∀ j, ((w j : GL (l ⊕ l) 𝒪) : Matrix (l ⊕ l) (l ⊕ l) 𝒪) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1) :
    Function.Bijective fun j ↦
      DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)))
        (map l (algebraMap 𝒪 K) (w j)) := by
  have hB := comap_borel (l := l) (IsFractionRing.injective 𝒪 K)
  -- The Iwasawa decomposition makes the map of double coset spaces from `𝒪` to `K` surjective.
  have h : Function.Bijective (DoubleCoset.quotientMap (map l (algebraMap 𝒪 K)) hB.ge
      (Subgroup.le_comap_map _ (klingenLevel l f i))) :=
    ⟨DoubleCoset.quotientMap_injective hB rfl, (DoubleCoset.quotientMap_surjective_iff _ _).2 <|
      Set.eq_univ_of_subset (Set.subset_mul_left _ (Subgroup.one_mem _))
        (borel_mul_range_map_algebraMap_eq_univ l 𝒪 K)⟩
  simpa only [Function.comp_def, DoubleCoset.quotientMap_apply_mk] using
    h.comp (bijective_mk_borel_klingenLevel hw)

/-- There are similitudes `w j` over the valuation ring `𝒪`, one for each `j`, that carry `e_i` to
`e_j`; for a local homomorphism `f` from `𝒪` to a field, they represent the double cosets
`B(K) \ GSp(l ⊕ l, K) / Π(f)`, `K` the field of fractions of `𝒪`. -/
theorem exists_bijective_mk_borel_map_klingenLevel (f : 𝒪 →+* F) [IsLocalHom f] (i : l) :
    ∃ w : l ⊕ l → GSp l 𝒪,
      (∀ j, ((w j : GL (l ⊕ l) 𝒪) : Matrix (l ⊕ l) (l ⊕ l) 𝒪) *ᵥ Pi.single (Sum.inl i) 1 =
        Pi.single j 1) ∧
      Function.Bijective fun j ↦
        DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)))
          (map l (algebraMap 𝒪 K) (w j)) := by
  choose w hw using fun j ↦ GLSymplectic.exists_mulVec_single_eq_single (R := 𝒪) (Sum.inl i) j
  exact ⟨fun j ↦ Subgroup.inclusion (GLSymplectic_le_GSp l 𝒪) (w j), hw,
    bijective_mk_borel_map_klingenLevel f hw⟩

/-- `B(K) \ GSp(l ⊕ l, K) / Π(f)` has `2g` elements, where `g` is the number of elements of `l`,
for a valuation ring `𝒪` with field of fractions `K` and a local homomorphism `f` from `𝒪` to a
field. -/
theorem natCard_doubleCosetQuotient_borel_map_klingenLevel (f : 𝒪 →+* F) [IsLocalHom f] (i : l) :
    Nat.card (DoubleCoset.Quotient (borel l K : Set (GSp l K))
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)))) = 2 * Fintype.card l := by
  obtain ⟨w, -, hw⟩ := exists_bijective_mk_borel_map_klingenLevel (K := K) f i
  rw [← Nat.card_congr (Equiv.ofBijective _ hw), Nat.card_eq_fintype_card, Fintype.card_sum,
    two_mul]

/-- `B(K) \ GSp(l ⊕ l, K) / Π(f)` is finite, written with the Borel subgroup as the range of its
inclusion. -/
instance finite_doubleCosetQuotient_range_borel_klingenLevel {f : 𝒪 →+* F} [IsLocalHom f]
    (i : l) :
    Finite (DoubleCoset.Quotient (((borel l K).subtype.range : Subgroup (GSp l K)) : Set (GSp l K))
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)))) := by
  rw [Subgroup.range_subtype]
  obtain ⟨w, -, hw⟩ := exists_bijective_mk_borel_map_klingenLevel (K := K) f i
  exact Finite.of_surjective _ hw.2

end ValuationRing

end GSp

end TauCeti
