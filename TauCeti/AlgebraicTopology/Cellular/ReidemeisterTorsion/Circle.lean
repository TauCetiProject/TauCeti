/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ReidemeisterTorsion
public import TauCeti.Topology.CWComplex.Classical.Circle
import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence

/-!
# The cellular torsion of the circle

Let `P ≠ 0` be a real period. The quotient map `(↑) : ℝ → AddCircle P` is the quotient covering
map of the action of the period group `zmultiples P` on `ℝ` by translation
(`AddCircle.isAddQuotientCoveringMap_coe`), here written multiplicatively, so that its deck group
`G = Multiplicative (zmultiples P)` has the group ring `R[G]`, a ring of Laurent polynomials in the
deck monomial `t` of translation by `P`. Give the circle its CW structure with one `0`-cell and one
`1`-cell (`TauCeti.addCircleCWComplex`). This file computes the cellular torsion class of this
cover (`TauCeti.cellularTorsionClass`): along every ring homomorphism `f : R[G] →+* Q` into a
reduced Artinian ring it is the componentwise inverse of the class of `f (1 - t)`
(`TauCeti.cellularTorsionClass_addCircle`). Into a field `K` it is the class of `f (1 - t)⁻¹`
(`TauCeti.cellularTorsionClass_addCircle_eq_inv`). For `R = ℤ` and the inclusion of `ℤ[G]` into its
field of fractions, this is the cellular torsion `τ = (1 - t)⁻¹` of the circle, up to signs and
deck monomials. Since `1 - t⁻¹ = -t⁻¹ (1 - t)`, the answer does not depend on which generator of
the deck group is called `t`.

## Main results

* `TauCeti.cellularTorsionClass_addCircle`: the cellular torsion class of the universal cover of
  the circle is the componentwise inverse of the class of `f (1 - t)`.
* `TauCeti.cellularTorsionClass_addCircle_eq_inv`: into a field, it is the class of
  `f (1 - t)⁻¹`.

## Implementation notes

The class is computed from the based cellular complex of the lift, for any choice of lifts of the
two cells. A lifted `1`-cell is a path in `ℝ` whose interior avoids the multiples of `P`, whose
endpoints are multiples of `P`, and whose image covers the circle: so its endpoints are two
consecutive multiples of `P`, at distance `P`. The cellular boundary of a `1`-cell is the
difference of its endpoints (`TauCeti.cellularIncidence_zero`), so the differential of the based
complex over `R[G]` is the `1 × 1` matrix `g (t - 1)` or `g (1 - t)` for a deck monomial `g`.
The torsion of a complex of rank one in degrees `1` and `0` with differential `a` is the
componentwise inverse of `f a`
(`HomologicalComplex.componentwiseReidemeisterTorsion_eq_componentwiseInv_of_rank_one`).

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, Example 1.7, p. 215 (the circle, whose cellular torsion is `(1 - t)⁻¹`).
-/

public section

open Set Topology Topology.RelCWComplex
open AddSubgroup (zmultiples)

namespace TauCeti

/-! ### Paths in `ℝ` lifting the `1`-cell -/

/-- A continuous path on `(-1, 1)` in `ℝ` avoiding the multiples of `P > 0` stays strictly between
two consecutive multiples of `P`. -/
private theorem exists_mapsTo_Ioo {P : ℝ} (hP : 0 < P) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Ioo (-1) 1)) (hint : ∀ t ∈ Ioo (-1 : ℝ) 1, γ t ∉ zmultiples P) :
    ∃ L ∈ zmultiples P, MapsTo γ (Ioo (-1) 1) (Ioo L (L + P)) := by
  set L : ℝ := ⌊γ 0 / P⌋ * P
  have hLM : L ∈ zmultiples P := ⟨⌊γ 0 / P⌋, zsmul_eq_mul _ _⟩
  have hUM : L + P ∈ zmultiples P := add_mem hLM (AddSubgroup.mem_zmultiples P)
  have h0 : γ 0 ∈ Ioo L (L + P) := by
    refine ⟨lt_of_le_of_ne ((le_div_iff₀ hP).1 (Int.floor_le _)) fun h ↦
      hint 0 (by norm_num) (h ▸ hLM), ?_⟩
    have := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (γ 0 / P))
    linarith
  -- The image of the path is connected and contains `γ 0`, which lies strictly between `L` and
  -- `L + P`, so it contains neither of them.
  have hS : IsPreconnected (γ '' Ioo (-1) 1) := isPreconnected_Ioo.image _ hγ
  have h0' : γ 0 ∈ γ '' Ioo (-1) 1 := ⟨0, by norm_num, rfl⟩
  refine ⟨L, hLM, fun t ht ↦ ⟨lt_of_not_ge fun h ↦ ?_, lt_of_not_ge fun h ↦ ?_⟩⟩
  · obtain ⟨u, hu, huL⟩ := hS.Icc_subset ⟨t, ht, rfl⟩ h0' ⟨h, h0.1.le⟩
    exact hint u hu (huL ▸ hLM)
  · obtain ⟨u, hu, huU⟩ := hS.Icc_subset h0' ⟨t, ht, rfl⟩ ⟨h0.2.le, h⟩
    exact hint u hu (huU ▸ hUM)

/-- A continuous path `γ` on `[-1, 1]` in `ℝ` whose interior avoids the multiples of `P > 0`, and
meets every coset of `zmultiples P` other than `zmultiples P` itself, has endpoints at distance
`P`. -/
private theorem sub_eq_or_sub_eq_neg_of_pos {P : ℝ} (hP : 0 < P) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc (-1) 1))
    (hint : ∀ t ∈ Ioo (-1 : ℝ) 1, γ t ∉ zmultiples P)
    (hsurj : ∀ z ∉ zmultiples P, ∃ t ∈ Ioo (-1 : ℝ) 1, γ t - z ∈ zmultiples P) :
    γ (-1) - γ 1 = P ∨ γ (-1) - γ 1 = -P := by
  -- The interior of the path lies strictly between consecutive multiples `L` and `L + P`.
  obtain ⟨L, hLM, hL⟩ := exists_mapsTo_Ioo hP (hγ.mono Ioo_subset_Icc_self) hint
  -- It covers the open interval between `L` and `L + P`, on which the
  -- projection to `AddCircle P` is injective.
  have hcover : Ioo L (L + P) ⊆ γ '' Icc (-1) 1 := fun z hz ↦ by
    have hzM : z ∉ zmultiples P := fun h ↦ hz.1.ne' <| AddCircle.injOn_coe_Ico P L
      (Ioo_subset_Ico_self hz) ⟨le_rfl, by linarith⟩
      (((QuotientAddGroup.eq_zero_iff z).2 h).trans ((QuotientAddGroup.eq_zero_iff L).2 hLM).symm)
    obtain ⟨t, ht, htz⟩ := hsurj z hzM
    exact ⟨t, Ioo_subset_Icc_self ht, AddCircle.injOn_coe_Ico P L (Ioo_subset_Ico_self (hL ht))
      (Ioo_subset_Ico_self hz) (QuotientAddGroup.eq_iff_sub_mem.2 htz)⟩
  -- Its image is closed, so it contains `L` and `L + P`, which are not values in the interior.
  have hends (x : ℝ) (hx : x = L ∨ x = L + P) : x = γ (-1) ∨ x = γ 1 := by
    have hxM : x ∈ zmultiples P := by
      rcases hx with rfl | rfl
      exacts [hLM, add_mem hLM (AddSubgroup.mem_zmultiples P)]
    have hcl : closure (Ioo L (L + P)) ⊆ γ '' Icc (-1) 1 :=
      (isCompact_Icc.image_of_continuousOn hγ).isClosed.closure_subset_iff.2 hcover
    rw [closure_Ioo (by linarith)] at hcl
    have hxI : x ∈ Icc L (L + P) := by rcases hx with h | h <;> rw [h] <;> constructor <;> linarith
    obtain ⟨t, ht, rfl⟩ := hcl hxI
    by_contra! h
    exact hint t ⟨lt_of_le_of_ne ht.1 fun h' ↦ h.1 (by rw [h']),
      lt_of_le_of_ne ht.2 fun h' ↦ h.2 (by rw [h'])⟩ hxM
  rcases hends L (.inl rfl) with h₁ | h₁ <;> rcases hends (L + P) (.inr rfl) with h₂ | h₂
  · linarith
  · exact .inr (by linarith)
  · exact .inl (by linarith)
  · linarith

/-- The statement of `sub_eq_or_sub_eq_neg_of_pos` for any nonzero period, since `zmultiples P`
is `zmultiples |P|`. -/
private theorem sub_eq_or_sub_eq_neg {P : ℝ} (hP : P ≠ 0) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc (-1) 1))
    (hint : ∀ t ∈ Ioo (-1 : ℝ) 1, γ t ∉ zmultiples P)
    (hsurj : ∀ z ∉ zmultiples P, ∃ t ∈ Ioo (-1 : ℝ) 1, γ t - z ∈ zmultiples P) :
    γ (-1) - γ 1 = P ∨ γ (-1) - γ 1 = -P := by
  rw [← zmultiples_abs] at hint hsurj
  rcases sub_eq_or_sub_eq_neg_of_pos (abs_pos.2 hP) hγ hint hsurj with h | h <;>
    rcases abs_choice P with hP | hP <;> rw [hP] at h <;> simp [h]

/-! ### The lifted cells of the circle -/

variable (P : ℝ) [NeZero P]
  (hG : IsQuotientCoveringMap ((↑) : ℝ → AddCircle P) (Multiplicative (zmultiples P)))

/-- **The endpoints of a lifted `1`-cell of the circle.** In the CW structure on `ℝ` lifted from the
one on `AddCircle P`, the characteristic map of a `1`-cell sends `-1` and `1` to two multiples of
`P` at distance `P`. -/
private theorem map_one_mem_zmultiples_and_sub (j : letI := addCircleCWComplex P
      letI := cwComplexPreimage univ hG.isCoveringMap
      cell (((↑) : ℝ → AddCircle P) ⁻¹' univ) 1) :
    letI := addCircleCWComplex P
    letI := cwComplexPreimage univ hG.isCoveringMap
    map 1 j (fun _ ↦ -1) ∈ zmultiples P ∧ map 1 j (fun _ ↦ 1) ∈ zmultiples P ∧
      (map 1 j (fun _ ↦ -1) - map 1 j (fun _ ↦ 1) = P ∨
        map 1 j (fun _ ↦ -1) - map 1 j (fun _ ↦ 1) = -P) := by
  let := addCircleCWComplex P
  let := cwComplexPreimage univ hG.isCoveringMap
  set i := (cellPreimageEquiv univ hG.isCoveringMap 1 j).1
  -- The path `γ` runs along the lifted cell and lies over the `1`-cell `i` of the circle, whose
  -- open cell is the complement of `0`.
  set γ : ℝ → ℝ := fun t ↦ map 1 j (fun _ ↦ t)
  have hnorm (t : ℝ) : ‖(fun _ ↦ t : Fin 1 → ℝ)‖ = |t| := by
    rw [pi_norm_const, Real.norm_eq_abs]
  have hlift (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ((γ t : ℝ) : AddCircle P) = map 1 i (fun _ ↦ t) := by
    have := apply_map_cellPreimageEquiv_symm univ hG.isCoveringMap
      (cellPreimageEquiv univ hG.isCoveringMap 1 j) (x := fun _ ↦ t)
      (by rw [mem_closedBall_zero_iff, hnorm, abs_le]; exact ht)
    rwa [Equiv.symm_apply_apply] at this
  have hmem {x : ℝ} : x ∈ zmultiples P ↔ (x : AddCircle P) = 0 :=
    (QuotientAddGroup.eq_zero_iff x).symm
  have hγ : ContinuousOn γ (Icc (-1) 1) :=
    (continuousOn 1 j).comp (continuous_pi fun _ ↦ continuous_id).continuousOn fun t ht ↦ by
      rw [mem_closedBall_zero_iff, hnorm, abs_le]; exact ht
  have hend (t : ℝ) (ht : t = -1 ∨ t = 1) : γ t ∈ zmultiples P := by
    rw [hmem, hlift t (by rcases ht with rfl | rfl <;> norm_num), ← mem_singleton_iff,
      ← skeletonLT_addCircleCWComplex_one P]
    refine cellFrontier_subset_skeletonLT 1 i ?_
    rw [cellFrontier_one_eq]
    exact mem_image_of_mem _ (by rcases ht with rfl | rfl <;> [exact .inl rfl; exact .inr rfl])
  have hint (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t ∉ zmultiples P := by
    rw [hmem, hlift t (Ioo_subset_Icc_self ht), ← mem_singleton_iff, ← mem_compl_iff,
      ← openCell_addCircleCWComplex_one P i]
    exact mem_image_of_mem _ (by rw [mem_ball_zero_iff, hnorm, abs_lt]; exact ht)
  have hsurj (z : ℝ) (hz : z ∉ zmultiples P) :
      ∃ t ∈ Ioo (-1 : ℝ) 1, γ t - z ∈ zmultiples P := by
    rw [hmem, ← mem_singleton_iff, ← mem_compl_iff, ← openCell_addCircleCWComplex_one P i] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    have hx' : x 0 ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_ball_zero_iff] at hx
      exact abs_lt.1 ((norm_le_pi_norm x 0).trans_lt hx)
    have hxc : x = fun _ ↦ x 0 := funext fun k ↦ by rw [Subsingleton.elim k 0]
    refine ⟨x 0, hx', QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
    rw [hlift _ (Ioo_subset_Icc_self hx'), ← hxc, hxz]
  exact ⟨hend _ (.inl rfl), hend _ (.inr rfl),
    sub_eq_or_sub_eq_neg (NeZero.ne P) hγ hint hsurj⟩

/-- The lift of a `0`-cell of the circle to `ℝ` is a multiple of `P`. -/
private theorem map_zero_mem_zmultiples (c : letI := addCircleCWComplex P
      letI := cwComplexPreimage univ hG.isCoveringMap
      cell (((↑) : ℝ → AddCircle P) ⁻¹' univ) 0) :
    letI := addCircleCWComplex P
    letI := cwComplexPreimage univ hG.isCoveringMap
    map 0 c ![] ∈ zmultiples P := by
  let := addCircleCWComplex P
  let := cwComplexPreimage univ hG.isCoveringMap
  have := apply_map_cellPreimageEquiv_symm univ hG.isCoveringMap
    (cellPreimageEquiv univ hG.isCoveringMap 0 c) (x := ![]) (by simp)
  rw [Equiv.symm_apply_apply] at this
  rw [← QuotientAddGroup.eq_zero_iff, this]
  exact map_addCircleCWComplex_zero P _ _

/-! ### The based cellular complex of the cover -/

variable (R : Type) [CommRing R]

/-- **The equivariant incidence numbers of the lifted circle.** The coefficient of `g` in the entry
of the differential of the based cellular complex of `ℝ → AddCircle P` over `R[G]` is the
incidence number of the lifted `0`-cell `g • s 0 i` in the lifted `1`-cell `s 1 j`: `1` if the
endpoint at `-1` of `s 1 j` is the point of `g • s 0 i`, minus `1` if the endpoint at `1` is. -/
private theorem coeff_toMatrix_d_addCircle
    (s : letI := addCircleCWComplex P
      letI := cwComplexPreimage univ hG.isCoveringMap
      ∀ n, cell (univ : Set (AddCircle P)) n → cell (((↑) : ℝ → AddCircle P) ⁻¹' univ) n)
    (hs : letI := addCircleCWComplex P
      ∀ n i, (cellPreimageEquiv univ hG.isCoveringMap n (s n i)).1 = i) {k : ℕ → ℕ}
    (e : letI := addCircleCWComplex P; ∀ n, cell (univ : Set (AddCircle P)) n ≃ Fin (k n))
    (r : Fin (extendRank k 0)) (q : Fin (extendRank k 1)) (g : Multiplicative (zmultiples P)) :
    letI := addCircleCWComplex P
    letI := cwComplexPreimage univ hG.isCoveringMap
    (LinearMap.toMatrix (cellularChainComplexGroupRingBasis univ hG R s hs e 1)
        (cellularChainComplexGroupRingBasis univ hG R s hs e 0)
        ((cellularChainComplexGroupRing univ hG R).d 1 0).hom r q).coeff g =
      (if map 1 (s 1 ((e 1).symm q)) (fun _ ↦ -1) = g • map 0 (s 0 ((e 0).symm r)) ![] then 1
        else 0) -
      if map 1 (s 1 ((e 1).symm q)) (fun _ ↦ 1) = g • map 0 (s 0 ((e 0).symm r)) ![] then 1
        else 0 := by
  let := addCircleCWComplex P
  let := cwComplexPreimage univ hG.isCoveringMap
  let := cellPreimageMulAction (univ : Set (AddCircle P)) hG 0
  -- `toMatrix_cellularChainComplexGroupRing_d` is stated in degree `((0 + 1 : ℕ) : ℤ)`, which is
  -- `1` by evaluation of the numerals.
  refine (toMatrix_cellularChainComplexGroupRing_d univ hG R s hs e 0 r q g).trans ?_
  rw [← cellularIncidence_def, cellularIncidence_zero, coe_cellAttachingMap_one_apply,
    coe_cellAttachingMap_one_apply, sphereMinus_coord, spherePlus_coord,
    openCell_zero_eq_singleton, map_smul_cellPreimage]
  simp only [mem_singleton_iff]

/-- **The differential of the based cellular complex of the lifted circle** is, in the bases of
lifted cells, the `1 × 1` matrix `± g (1 - t)` for a deck monomial `g`, where `t` is the deck
monomial of translation by `P`. -/
private theorem exists_toMatrix_d_addCircle_eq
    (s : letI := addCircleCWComplex P
      letI := cwComplexPreimage univ hG.isCoveringMap
      ∀ n, cell (univ : Set (AddCircle P)) n → cell (((↑) : ℝ → AddCircle P) ⁻¹' univ) n)
    (hs : letI := addCircleCWComplex P
      ∀ n i, (cellPreimageEquiv univ hG.isCoveringMap n (s n i)).1 = i) {k : ℕ → ℕ}
    (e : letI := addCircleCWComplex P; ∀ n, cell (univ : Set (AddCircle P)) n ≃ Fin (k n)) :
    letI := addCircleCWComplex P
    ∃ (h : Multiplicative (zmultiples P)) (ε : R), (ε = 1 ∨ ε = -1) ∧ ∀ r q,
      LinearMap.toMatrix (cellularChainComplexGroupRingBasis univ hG R s hs e 1)
        (cellularChainComplexGroupRingBasis univ hG R s hs e 0)
        ((cellularChainComplexGroupRing univ hG R).d 1 0).hom r q =
      MonoidAlgebra.single h ε *
        (1 - MonoidAlgebra.single (Multiplicative.ofAdd ⟨P, AddSubgroup.mem_zmultiples P⟩) 1) := by
  let := addCircleCWComplex P
  let := cwComplexPreimage univ hG.isCoveringMap
  have hcard := nat_card_cell_addCircleCWComplex P
  obtain ⟨hsub₀, ⟨i₀⟩⟩ := Nat.card_eq_one_iff_unique.1 (by simp [hcard] : Nat.card (cell
    (univ : Set (AddCircle P)) 0) = 1)
  obtain ⟨hsub₁, ⟨i₁⟩⟩ := Nat.card_eq_one_iff_unique.1 (by simp [hcard] : Nat.card (cell
    (univ : Set (AddCircle P)) 1) = 1)
  have hx₀ := map_zero_mem_zmultiples P hG (s 0 i₀)
  obtain ⟨ha, hb, hab⟩ := map_one_mem_zmultiples_and_sub P hG (s 1 i₁)
  -- The deck classes `ga` and `gb` of the two endpoints, relative to the lift of the `0`-cell.
  set ga : Multiplicative (zmultiples P) := .ofAdd ⟨_, sub_mem ha hx₀⟩
  set gb : Multiplicative (zmultiples P) := .ofAdd ⟨_, sub_mem hb hx₀⟩
  have hiff (y : ℝ) (hy : y - map 0 (s 0 i₀) ![] ∈ zmultiples P)
      (g : Multiplicative (zmultiples P)) :
      y = g • map 0 (s 0 i₀) ![] ↔ g = .ofAdd ⟨_, hy⟩ := by
    rw [← ofAdd_toAdd g, ofAdd_smul, AddSubmonoid.vadd_def, vadd_eq_add,
      (Multiplicative.ofAdd).injective.eq_iff, Subtype.ext_iff]
    constructor <;> intro h <;> linarith
  have hentry (r q) : LinearMap.toMatrix (cellularChainComplexGroupRingBasis univ hG R s hs e 1)
      (cellularChainComplexGroupRingBasis univ hG R s hs e 0)
      ((cellularChainComplexGroupRing univ hG R).d 1 0).hom r q =
        MonoidAlgebra.single ga 1 - MonoidAlgebra.single gb 1 := by
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
    rw [coeff_toMatrix_d_addCircle, Subsingleton.elim ((e 0).symm r) i₀,
      Subsingleton.elim ((e 1).symm q) i₁]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, _root_.sub_apply,
      Finsupp.single_apply]
    exact congrArg₂ _ (if_congr (hiff _ _ g) rfl rfl) (if_congr (hiff _ _ g) rfl rfl)
  -- The two endpoints differ by translation by `P`, in one direction or the other.
  have hmul (x y : ℝ) (hx : x - map 0 (s 0 i₀) ![] ∈ zmultiples P)
      (hy : y - map 0 (s 0 i₀) ![] ∈ zmultiples P) (hxy : x - y = P) :
      (.ofAdd ⟨_, hx⟩ : Multiplicative (zmultiples P)) =
        .ofAdd ⟨_, hy⟩ * .ofAdd ⟨P, AddSubgroup.mem_zmultiples P⟩ :=
    Multiplicative.toAdd.injective (Subtype.ext (by simp; linarith))
  rcases hab with hab | hab
  · have hg : ga = gb * .ofAdd ⟨P, AddSubgroup.mem_zmultiples P⟩ :=
      hmul _ _ (sub_mem ha hx₀) (sub_mem hb hx₀) hab
    refine ⟨gb, -1, .inr rfl, fun r q ↦ ?_⟩
    rw [hentry, hg, mul_sub, mul_one, MonoidAlgebra.single_mul_single, neg_one_mul,
      MonoidAlgebra.single_neg, MonoidAlgebra.single_neg]
    abel
  · have hg : gb = ga * .ofAdd ⟨P, AddSubgroup.mem_zmultiples P⟩ :=
      hmul _ _ (sub_mem hb hx₀) (sub_mem ha hx₀) (by rw [← neg_sub, hab, neg_neg])
    refine ⟨ga, 1, .inl rfl, fun r q ↦ ?_⟩
    rw [hentry, hg, mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one]

/-! ### The torsion -/

variable {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]

/-- **The cellular torsion of the circle.** For a nonzero period `P`, the cellular torsion class of
the cover `ℝ → AddCircle P` with deck group `G = Multiplicative (zmultiples P)`, for the CW
structure on the circle with one `0`-cell and one `1`-cell, along a ring homomorphism
`f : R[G] →+* Q` into a reduced Artinian ring, is the componentwise inverse of the class of
`f (1 - t)`, where `t` is the deck monomial of translation by `P`. Its component is `f (1 - t)⁻¹`
in the residue fields of `Q` where `f (1 - t)` does not vanish, and `0` in the others. -/
theorem cellularTorsionClass_addCircle
    (f : MonoidAlgebra R (Multiplicative (zmultiples P)) →+* Q) :
    letI := addCircleCWComplex P
    haveI := (finite_addCircleCWComplex P).toFiniteType
    cellularTorsionClass (univ : Set (AddCircle P)) hG R f =
      TorsionClass.componentwiseInv _ (TorsionClass.mk _ (f (1 - MonoidAlgebra.of R _
        (Multiplicative.ofAdd ⟨P, AddSubgroup.mem_zmultiples P⟩)))) := by
  let := addCircleCWComplex P
  have := (finite_addCircleCWComplex P).toFiniteType
  let := cwComplexPreimage (univ : Set (AddCircle P)) hG.isCoveringMap
  -- Compute the class with any lifts of the cells, numbered in any way.
  obtain ⟨s, hs⟩ : ∃ s : ∀ n, cell (univ : Set (AddCircle P)) n →
      cell (((↑) : ℝ → AddCircle P) ⁻¹' univ) n,
      ∀ n i, (cellPreimageEquiv _ hG.isCoveringMap n (s n i)).1 = i :=
    ⟨fun n i ↦ (exists_cellPreimageEquiv_fst_eq _ hG.isCoveringMap hG.surjective i).choose,
      fun n i ↦ (exists_cellPreimageEquiv_fst_eq _ hG.isCoveringMap hG.surjective i).choose_spec⟩
  have (n : ℕ) : _root_.Finite (cell (univ : Set (AddCircle P)) n) :=
    RelCWComplex.FiniteType.finite_cell n
  rw [← mk_cellularReidemeisterTorsion s hs
    (fun n ↦ Finite.equivFin (cell (univ : Set (AddCircle P)) n)) f]
  -- The based complex has one basis vector in each of the degrees `0` and `1`.
  have hn (i : ℤ) : extendRank (fun n ↦ Nat.card (cell (univ : Set (AddCircle P)) n)) i =
      if i = 0 ∨ i = 1 then 1 else 0 := by
    cases i with
    | ofNat m =>
      simp only [extendRank, nat_card_cell_addCircleCWComplex, Int.ofNat_eq_natCast]
      split_ifs <;> omega
    | negSucc m => simp [extendRank]
  obtain ⟨h, ε, hε, hd⟩ := exists_toMatrix_d_addCircle_eq P hG R s hs
    (fun n ↦ Finite.equivFin (cell (univ : Set (AddCircle P)) n))
  rw [cellularReidemeisterTorsion_def,
    HomologicalComplex.componentwiseReidemeisterTorsion_eq_componentwiseInv_of_rank_one hn hd,
    ← TorsionClass.componentwiseInv_mk]
  -- The entry `± [h] (1 - t)` has the class of `1 - t`.
  have hm : (((Units.map (f : MonoidAlgebra R _ →* Q)).comp
      (MonoidAlgebra.of R (Multiplicative (zmultiples P))).toHomUnits h : Qˣ) : Q) =
        f (MonoidAlgebra.single h 1) := by
    simp
  congr 1
  rw [MonoidAlgebra.of_apply, map_mul]
  rcases hε with rfl | rfl
  · rw [← hm, TorsionClass.mk_monomial_mul]
  · rw [MonoidAlgebra.single_neg, map_neg, neg_mul, TorsionClass.mk_neg, ← hm,
      TorsionClass.mk_monomial_mul]

/-- **The cellular torsion of the circle is `(1 - t)⁻¹`.** Along a ring homomorphism
`f : R[G] →+* K` into a field, the cellular torsion class of the cover `ℝ → AddCircle P` is the
class of `f (1 - t)⁻¹`, where `t` is the deck monomial of translation by `P`. For `R = ℤ` and the
inclusion of `ℤ[G]` into its field of fractions, this is the torsion `(1 - t)⁻¹` of the circle. -/
theorem cellularTorsionClass_addCircle_eq_inv {K : Type*} [Field K]
    (f : MonoidAlgebra R (Multiplicative (zmultiples P)) →+* K) :
    letI := addCircleCWComplex P
    haveI := (finite_addCircleCWComplex P).toFiniteType
    cellularTorsionClass (univ : Set (AddCircle P)) hG R f =
      TorsionClass.mk _ (f (1 - MonoidAlgebra.of R _
        (Multiplicative.ofAdd ⟨P, AddSubgroup.mem_zmultiples P⟩)))⁻¹ := by
  rw [cellularTorsionClass_addCircle, TorsionClass.componentwiseInv_mk,
    IsArtinianRing.componentwiseInv_eq_inv]

end TauCeti
