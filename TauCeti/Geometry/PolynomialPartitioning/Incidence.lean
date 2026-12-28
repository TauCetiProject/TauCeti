/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Incidence.Basic
import TauCeti.Geometry.PolynomialPartitioning.Circles
import TauCeti.Geometry.PolynomialPartitioning.Lines
import TauCeti.Geometry.PolynomialPartitioning.Partitioning
import TauCeti.RingTheory.MvPolynomial.Bezout.LineIntersection

/-!
# The incidence theorem for lines and circles

Let `P` be a set of `m` points of the Euclidean plane and let `Γ` be a set of `n` lines and circles
with `k` degrees of freedom and multiplicity `s`: two distinct members share at most `s` points, and
at most `s` members contain `k` given distinct points. The incidence theorem of Pach and Sharir
bounds the number of pairs of a point of `P` and a member of `Γ` through it by a constant times
`m ^ (k / (2 * k - 1)) * n ^ ((2 * k - 2) / (2 * k - 1)) + m + n`, where the constant depends only
on `k` and `s`. Lines have two degrees of freedom with multiplicity one, and for them this is the
theorem of Szemerédi and Trotter, with main term `m ^ (2 / 3) * n ^ (2 / 3)`.

## Main results

* `Finset.incidences_le_of_hasDegreesOfFreedom`: the incidence theorem for a finite set of lines
  and circles with `k` degrees of freedom and multiplicity `s`.
* `Finset.incidences_le_of_finrank_direction_eq_one`: the Szemerédi–Trotter theorem.

## Implementation notes

The proof is that of Kaplan, Matoušek and Sharir. If there are more points than pairs of members, or
more members than sequences of `k` points, one of the two elementary bounds of
`TauCeti.Combinatorics.Incidence.Basic` suffices. Otherwise a family of polynomials with sum of
degrees `D` cuts the plane into sign classes, the cells, with few points of `P` in each
(`Finset.exists_partitioning_polynomials_finset`). A line or a circle meets at most `2 * D + 1`
cells, so the second elementary bound can be summed over the cells
(`Finset.incidences_le_mul_card_add_mul_pow_mul_card_of_cells`). On the zero set, a line or a circle
that is not contained in it has at most `2 * D` points, and it contains at most `3 / 2 * D` lines
and circles, to which the first elementary bound applies.

The members of `Γ` are sets, so that lines and circles can occur in one family. The theorem holds
for every `k`, although it is only of interest for `k ≥ 2`: for `k ≤ 1` the multiplicity already
bounds the number of members through a point.

## References

* János Pach and Micha Sharir, *On the number of incidences between points and curves*, Combin.
  Probab. Comput. 7 (1998), 121–127, for the incidence theorem.
* Endre Szemerédi and William T. Trotter, *Extremal problems in discrete geometry*, Combinatorica 3
  (1983), 381–392, for the case of lines.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517, Theorem 4.1 and its proof in §4, for algebraic curves of bounded degree in the place of
  lines and circles.
-/

public section

open Metric Module MvPolynomial
open scoped Finset

namespace Finset

/-! ### Lines and circles against a family of polynomials -/

/-- A subset of the Euclidean plane that is a line. -/
private def IsLine (γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
    finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) = γ

/-- A subset of the Euclidean plane that is a circle of positive radius. -/
private def IsCircle (γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ sphere c r = γ

variable {γ : Set (EuclideanSpace ℝ (Fin 2))} {Γ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}

/-- A line or a circle meets at most `2 * ∑ j, deg (f j) + 1` sign classes of `f`. -/
private theorem encard_setOf_inter_signClass_nonempty_le (hγ : IsLine γ ∨ IsCircle γ) {J : ℕ}
    (f : Fin J → MvPolynomial (Fin 2) ℝ) :
    {ε | (γ ∩ WithLp.ofLp ⁻¹' signClass f ε).Nonempty}.encard ≤
      (2 * ∑ j, (f j).totalDegree + 1 : ℕ) := by
  obtain ⟨ℓ, hℓ, rfl⟩ | ⟨c, r, -, rfl⟩ := hγ
  · exact (encard_setOf_line_inter_signClass_nonempty_le
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv.toAffineMap hℓ f).trans
        (Nat.cast_le.2 (by omega))
  · exact (encard_setOf_sphere_inter_signClass_nonempty_le c r f).trans
      (Nat.cast_le.2 (by omega))

/-- A line or a circle that is not contained in the zero set of `f` meets it in at most
`2 * deg f` points. -/
private theorem encard_inter_zeroSet_le (hγ : IsLine γ ∨ IsCircle γ) {f : MvPolynomial (Fin 2) ℝ}
    (hf : ¬ γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    (γ ∩ WithLp.ofLp ⁻¹' zeroSet f).encard ≤ (2 * f.totalDegree : ℕ) := by
  obtain ⟨ℓ, hℓ, rfl⟩ | ⟨c, r, -, rfl⟩ := hγ
  · exact (encard_line_inter_zeroSet_le
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv.toAffineMap hℓ hf).trans
        (Nat.cast_le.2 (by omega))
  · exact encard_sphere_inter_zeroSet_le hf

/-- The zero set of a nonzero polynomial `f` contains at most `deg f` lines. -/
private theorem card_le_totalDegree_of_isLine (hΓ : ∀ γ ∈ Γ, IsLine γ)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hΓf : ∀ γ ∈ Γ, γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    #Γ ≤ f.totalDegree := by
  classical
  choose! ℓ hℓ hℓγ using hΓ
  have hinj : Set.InjOn ℓ Γ := fun γ hγ γ' hγ' h => by rw [← hℓγ γ hγ, ← hℓγ γ' hγ', h]
  rw [← card_image_of_injOn hinj]
  refine card_lines_le_totalDegree (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv hf ?_ ?_
  · exact forall_mem_image.2 hℓ
  · exact forall_mem_image.2 fun γ hγ => (hℓγ γ hγ).trans_subset (hΓf γ hγ)

/-- The zero set of a nonzero polynomial `f` contains at most `deg f / 2` circles. -/
private theorem two_mul_card_le_totalDegree_of_isCircle (hΓ : ∀ γ ∈ Γ, IsCircle γ)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hΓf : ∀ γ ∈ Γ, γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    2 * #Γ ≤ f.totalDegree := by
  classical
  choose! c r hr hγ using hΓ
  let S (γ : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨c γ, r γ⟩
  have hinj : Set.InjOn S Γ := fun γ h γ' h' hS => (hγ γ h).symm.trans <|
    (congrArg (fun T : EuclideanGeometry.Sphere _ => sphere T.center T.radius) hS).trans (hγ γ' h')
  rw [← card_image_of_injOn hinj]
  refine two_mul_card_spheres_le_totalDegree hf ?_ ?_
  · exact forall_mem_image.2 hr
  · exact forall_mem_image.2 fun γ h => (hγ γ h).trans_subset (hΓf γ h)

/-- The zero set of a nonzero polynomial `f` contains at most `3 / 2 * deg f` lines and
circles. -/
private theorem two_mul_card_le_three_mul_totalDegree (hΓ : ∀ γ ∈ Γ, IsLine γ ∨ IsCircle γ)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hΓf : ∀ γ ∈ Γ, γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    2 * #Γ ≤ 3 * f.totalDegree := by
  classical
  have h₁ := card_le_totalDegree_of_isLine (Γ := {γ ∈ Γ | IsLine γ})
    (fun γ hγ => (mem_filter.1 hγ).2) hf fun γ hγ => hΓf γ (mem_filter.1 hγ).1
  have h₂ := two_mul_card_le_totalDegree_of_isCircle (Γ := {γ ∈ Γ | ¬ IsLine γ})
    (fun γ hγ => (hΓ γ (mem_filter.1 hγ).1).resolve_left (mem_filter.1 hγ).2) hf
    fun γ hγ => hΓf γ (mem_filter.1 hγ).1
  have := card_filter_add_card_filter_not (s := Γ) fun γ => IsLine γ
  omega

/-! ### Counting incidences in the cells and on the zero set -/

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {k s J M D : ℕ}
  {f : Fin J → MvPolynomial (Fin 2) ℝ}

/-- The incidences at points off the zero sets of a family `f` of polynomials with sum of degrees
`D`, each of whose sign classes contains at most `M` points of `P`. -/
private theorem incidences_filter_forall_ne_zero_le
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) => ∀ j, eval p.ofLp (f j) ≠ 0]
    (hΓ : ∀ γ ∈ Γ, IsLine γ ∨ IsCircle γ) (h : HasDegreesOfFreedom Γ k s)
    (hD : ∑ j, (f j).totalDegree = D)
    (hM : ∀ ε, ((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ WithLp.ofLp ⁻¹' signClass f ε).ncard ≤ M) :
    incidences {p ∈ P | ∀ j, eval p.ofLp (f j) ≠ 0} Γ ≤
      (k - 1) * ((2 * D + 1) * #Γ) + s * M ^ (k - 1) * #P := by
  classical
  -- The cell of a point is its vector of signs.
  let c (p : EuclideanSpace ℝ (Fin 2)) (j : Fin J) : Bool := decide (0 < eval p.ofLp (f j))
  have hc {p : EuclideanSpace ℝ (Fin 2)} (hp : ∀ j, eval p.ofLp (f j) ≠ 0) :
      p.ofLp ∈ signClass f (c p) := mem_signClass.2 fun j => by
    by_cases h0 : 0 < eval p.ofLp (f j)
    · simp [c, h0]
    · simpa [c, h0] using lt_of_le_of_ne (not_lt.1 h0) (hp j)
  refine (incidences_le_mul_card_add_mul_pow_mul_card_of_cells _ Γ c (k := k) (s := s) (M := M)
    (B := 2 * D + 1) (fun T _ hT => h.encard_setOf_forall_mem_le T hT) (fun ε => ?_)
    fun γ hγ => ?_).trans (by gcongr; exact filter_subset _ _)
  · refine le_trans ?_ (hM ε)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun p hp => ?_) (P.finite_toSet.inter_of_left _)
    simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
    exact ⟨hp.1.1, hp.2 ▸ hc hp.1.2⟩
  · rw [← hD]
    refine Nat.cast_le.1 ((card_le_encard fun ε hε => ?_).trans
      (encard_setOf_inter_signClass_nonempty_le (hΓ γ hγ) f))
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hε
    simp only [mem_filter] at hp
    exact ⟨p, hp.2, hc hp.1.2⟩

/-- The first elementary bound for incidences, for a family with `k` degrees of freedom. -/
private theorem incidences_le_card_add_mul_sq_of_hasDegreesOfFreedom
    (h : HasDegreesOfFreedom Γ k s) : incidences P Γ ≤ #P + s * #Γ ^ 2 := by
  refine incidences_le_card_add_mul_sq P Γ fun γ hγ γ' hγ' hne => ?_
  refine (Set.encard_le_encard ?_).trans (h.encard_setOf_mem_and_mem_le γ hγ γ' hγ' hne)
  exact fun p hp => hp.2

/-- The incidences at points on the zero set of a nonzero polynomial of degree at most `D`: a
member that is not contained in the zero set contributes at most `2 * D`, and there are at most
`3 / 2 * D` other members. -/
private theorem incidences_le_of_subset_zeroSet
    (hΓ : ∀ γ ∈ Γ, IsLine γ ∨ IsCircle γ) (h : HasDegreesOfFreedom Γ k s)
    {g : MvPolynomial (Fin 2) ℝ} (hg : g ≠ 0) (hD : g.totalDegree ≤ D)
    (hP : ∀ p ∈ P, p.ofLp ∈ zeroSet g) :
    incidences P Γ ≤ 2 * D * #Γ + (#P + s * (3 * D / 2) ^ 2) := by
  classical
  rw [← filter_union_filter_not_eq (fun γ => ¬ γ ⊆ WithLp.ofLp ⁻¹' zeroSet g) Γ,
    incidences_union_right _ (disjoint_filter_filter_not _ _ _)]
  refine Nat.add_le_add ?_ ?_
  · rw [incidences_eq_sum_members, mul_comm (2 * D)]
    refine (sum_le_card_nsmul _ _ (2 * D) fun γ hγ => ?_).trans
      (by rw [smul_eq_mul, filter_union_filter_not_eq]; gcongr; exact filter_subset _ _)
    obtain ⟨hγΓ, hγg⟩ := mem_filter.1 hγ
    refine Nat.cast_le.1 (((card_le_encard fun p hp => ?_).trans
      (encard_inter_zeroSet_le (hΓ γ hγΓ) hγg)).trans (Nat.cast_le.2 (by omega)))
    obtain ⟨hpP, hpγ⟩ := mem_filter.1 hp
    exact ⟨hpγ, hP p hpP⟩
  · have hcard := two_mul_card_le_three_mul_totalDegree
      (Γ := {γ ∈ Γ | ¬¬ γ ⊆ WithLp.ofLp ⁻¹' zeroSet g})
      (fun γ hγ => hΓ γ (mem_filter.1 hγ).1) hg fun γ hγ => not_not.1 (mem_filter.1 hγ).2
    refine (incidences_le_card_add_mul_sq_of_hasDegreesOfFreedom
      (h.subset (filter_subset _ _))).trans ?_
    gcongr
    omega

/-- The incidences of `P` and `Γ`, counted with a family of nonzero polynomials with sum of
degrees `D`, each of whose sign classes contains at most `M` points of `P`. -/
private theorem incidences_le_of_ncard_inter_signClass_le
    (hΓ : ∀ γ ∈ Γ, IsLine γ ∨ IsCircle γ) (h : HasDegreesOfFreedom Γ k s)
    (hf : ∀ j, f j ≠ 0) (hD : ∑ j, (f j).totalDegree = D)
    (hM : ∀ ε, ((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ WithLp.ofLp ⁻¹' signClass f ε).ncard ≤ M) :
    incidences P Γ ≤ (k - 1) * ((2 * D + 1) * #Γ) + s * M ^ (k - 1) * #P +
      (2 * D * #Γ + (#P + s * (3 * D / 2) ^ 2)) := by
  classical
  rw [← filter_union_filter_not_eq (fun p => ∀ j, eval p.ofLp (f j) ≠ 0) P,
    incidences_union_left (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  refine Nat.add_le_add (incidences_filter_forall_ne_zero_le hΓ h hD hM) ?_
  refine (incidences_le_of_subset_zeroSet hΓ h (g := ∏ j, f j)
    (prod_ne_zero_iff.2 fun j _ => hf j) ((totalDegree_finsetProd _ _).trans_eq hD)
    fun p hp => ?_).trans (by gcongr; exact filter_subset _ _)
  obtain ⟨j, hj⟩ := not_forall.1 (mem_filter.1 hp).2
  exact mem_zeroSet.2 (by rw [map_prod]; exact prod_eq_zero (mem_univ j) (not_not.1 hj))

/-- The polynomial partitioning theorem for points of the Euclidean plane, with the degrees in the
form used below. -/
private theorem exists_partitioning_polynomials_plane (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (J : ℕ) : ∃ f : Fin J → MvPolynomial (Fin 2) ℝ, (∀ j, f j ≠ 0) ∧
      ((∑ j, (f j).totalDegree : ℕ) : ℝ) ≤ 6 * (2 : ℝ) ^ ((J : ℝ) / 2) ∧
      ∀ ε, ((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ WithLp.ofLp ⁻¹' signClass f ε).ncard ≤
        #P / 2 ^ J := by
  classical
  have hinj := WithLp.ofLp_injective (V := Fin 2 → ℝ) 2
  obtain ⟨f, hf, hfD, hfP⟩ := (P.image WithLp.ofLp).exists_partitioning_polynomials_finset J
  refine ⟨f, hf, ?_, fun ε => ?_⟩
  · simp only [Fintype.card_fin] at hfD
    push_cast at hfD ⊢
    linarith
  · have h := hfP ε
    rw [card_image_of_injective _ hinj, coe_image, ← Set.image_inter_preimage,
      Set.ncard_image_of_injective _ hinj] at h
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [mul_comm])

/-! ### The incidence theorem -/

/-- The estimate that balances the terms of the count of incidences. Here `a ^ (2 * l + 1)` is the
number of points and `b ^ (2 * l + 1)` the number of members, and `x ^ 2` is the number of cells up
to a factor `2`. -/
private theorem balance_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) {l s M D : ℕ}
    (hx : x * b = a ^ (l + 1)) (hx1 : 1 ≤ x) (hxa : x ^ 2 ≤ a ^ (2 * l + 1))
    (hD : (D : ℝ) ≤ 6 * x) (hM : (M : ℝ) ≤ 2 * (b ^ 2 / a)) :
    l * ((2 * D + 1) * b ^ (2 * l + 1)) + s * M ^ l * a ^ (2 * l + 1) +
        (2 * D * b ^ (2 * l + 1) + (a ^ (2 * l + 1) + s * (3 * D / 2) ^ 2)) ≤
      (13 * (l + 1) + (2 ^ (l + 1) + 81) * s) *
        (a ^ (l + 1) * b ^ (2 * l) + a ^ (2 * l + 1) + b ^ (2 * l + 1)) := by
  set T := a ^ (l + 1) * b ^ (2 * l) with hTdef
  have hT : x * b ^ (2 * l + 1) = T := by rw [hTdef, ← hx]; ring
  have hD1 : (2 * D + 1) * b ^ (2 * l + 1) ≤ 13 * T :=
    calc (2 * D + 1) * b ^ (2 * l + 1) ≤ (13 * x) * b ^ (2 * l + 1) := by gcongr; linarith
      _ = 13 * T := by rw [← hT]; ring
  have hD2 : 2 * D * b ^ (2 * l + 1) ≤ 12 * T :=
    calc 2 * D * b ^ (2 * l + 1) ≤ 2 * (6 * x) * b ^ (2 * l + 1) := by gcongr
      _ = 12 * T := by rw [← hT]; ring
  have hM' : (M : ℝ) ^ l * a ^ (2 * l + 1) ≤ 2 ^ l * T :=
    calc (M : ℝ) ^ l * a ^ (2 * l + 1) ≤ (2 * (b ^ 2 / a)) ^ l * a ^ (2 * l + 1) := by gcongr
      _ = 2 ^ l * T := by
        rw [hTdef, mul_pow, div_pow, ← pow_mul,
          show a ^ (2 * l + 1) = a ^ l * a ^ (l + 1) by ring]
        field_simp
  have hD3 : (3 * D / 2 : ℝ) ^ 2 ≤ 81 * a ^ (2 * l + 1) :=
    calc (3 * D / 2 : ℝ) ^ 2 ≤ (3 * (6 * x) / 2) ^ 2 := by gcongr
      _ = 81 * x ^ 2 := by ring
      _ ≤ 81 * a ^ (2 * l + 1) := by gcongr
  calc l * ((2 * D + 1) * b ^ (2 * l + 1)) + s * M ^ l * a ^ (2 * l + 1) +
        (2 * D * b ^ (2 * l + 1) + (a ^ (2 * l + 1) + s * (3 * D / 2) ^ 2))
      ≤ l * (13 * T) + s * (2 ^ l * T) +
        (12 * T + (a ^ (2 * l + 1) + s * (81 * a ^ (2 * l + 1)))) := by
        rw [mul_assoc (s : ℝ)]
        gcongr
    _ ≤ l * (13 * T) + s * (2 ^ l * T) +
        (12 * T + (a ^ (2 * l + 1) + s * (81 * a ^ (2 * l + 1)))) +
        (T + (2 ^ l + 81) * s * T + (13 * l + 12 + 2 ^ (l + 1) * s) * a ^ (2 * l + 1) +
          (13 * (l + 1) + (2 ^ (l + 1) + 81) * s) * b ^ (2 * l + 1)) :=
        le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- The incidence bound when there are more points than pairs of members, from the first elementary
bound. -/
private theorem incidences_le_of_sq_lt {l : ℕ} (h : HasDegreesOfFreedom Γ (l + 1) s) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP : (#P : ℝ) = a ^ (2 * l + 1))
    (hΓ : (#Γ : ℝ) = b ^ (2 * l + 1)) (hab : b ^ 2 < a) :
    (incidences P Γ : ℝ) ≤ (13 * (l + 1) + (2 ^ (l + 1) + 81) * s) *
      (a ^ (l + 1) * b ^ (2 * l) + a ^ (2 * l + 1) + b ^ (2 * l + 1)) := by
  have hle : (#Γ : ℝ) ^ 2 ≤ #P := by
    rw [hP, hΓ, ← pow_mul, mul_comm, pow_mul]
    gcongr
  have key : (incidences P Γ : ℝ) ≤ #P + s * (#Γ : ℝ) ^ 2 := by
    exact_mod_cast incidences_le_card_add_mul_sq_of_hasDegreesOfFreedom (P := P) h
  have hs : (0 : ℝ) ≤ 2 ^ (l + 1) * s := by positivity
  calc (incidences P Γ : ℝ) ≤ #P + s * (#Γ : ℝ) ^ 2 := key
    _ ≤ #P + s * #P := by gcongr
    _ = (1 + s) * a ^ (2 * l + 1) := by rw [← hP]; ring
    _ ≤ _ := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) l]
      · linarith [show 0 ≤ a ^ (l + 1) * b ^ (2 * l) + b ^ (2 * l + 1) by positivity]

/-- The incidence bound when there are more members than sequences of `l + 1` points, from the
second elementary bound. -/
private theorem incidences_le_of_pow_lt {l : ℕ} (h : HasDegreesOfFreedom Γ (l + 1) s) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP : (#P : ℝ) = a ^ (2 * l + 1))
    (hΓ : (#Γ : ℝ) = b ^ (2 * l + 1)) (hab : a ^ (l + 1) < b) :
    (incidences P Γ : ℝ) ≤ (13 * (l + 1) + (2 ^ (l + 1) + 81) * s) *
      (a ^ (l + 1) * b ^ (2 * l) + a ^ (2 * l + 1) + b ^ (2 * l + 1)) := by
  have hle : (#P : ℝ) ^ (l + 1) ≤ #Γ := by
    rw [hP, hΓ, ← pow_mul, mul_comm, pow_mul]
    gcongr
  have key : (incidences P Γ : ℝ) ≤ l * #Γ + s * (#P : ℝ) ^ (l + 1) := by
    exact_mod_cast incidences_le_mul_card_add_mul_pow P Γ (Nat.le_add_left 1 l) fun T _ hT =>
      h.encard_setOf_forall_mem_le T hT
  have hs : (0 : ℝ) ≤ 2 ^ (l + 1) * s := by positivity
  calc (incidences P Γ : ℝ) ≤ l * #Γ + s * (#P : ℝ) ^ (l + 1) := key
    _ ≤ l * #Γ + s * #Γ := by gcongr
    _ = (l + s) * b ^ (2 * l + 1) := by rw [← hΓ]; ring
    _ ≤ _ := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) l]
      · linarith [show 0 ≤ a ^ (l + 1) * b ^ (2 * l) + a ^ (2 * l + 1) by positivity]

/-- The incidence bound in the remaining range, by polynomial partitioning into about
`(a ^ (l + 1) / b) ^ 2` cells. -/
private theorem incidences_le_of_le_sq_of_le_pow (hΓ : ∀ γ ∈ Γ, IsLine γ ∨ IsCircle γ) {l : ℕ}
    (h : HasDegreesOfFreedom Γ (l + 1) s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hP : (#P : ℝ) = a ^ (2 * l + 1)) (hΓcard : (#Γ : ℝ) = b ^ (2 * l + 1))
    (hab : a ≤ b ^ 2) (hba : b ≤ a ^ (l + 1)) :
    (incidences P Γ : ℝ) ≤ (13 * (l + 1) + (2 ^ (l + 1) + 81) * s) *
      (a ^ (l + 1) * b ^ (2 * l) + a ^ (2 * l + 1) + b ^ (2 * l + 1)) := by
  set x := a ^ (l + 1) / b with hxdef
  have hxb : x * b = a ^ (l + 1) := div_mul_cancel₀ _ hb.ne'
  have hx1 : 1 ≤ x := (one_le_div hb).2 hba
  have hxa : x ^ 2 ≤ a ^ (2 * l + 1) := by
    rw [hxdef, div_pow, div_le_iff₀ (by positivity)]
    calc (a ^ (l + 1)) ^ 2 = a ^ (2 * l + 1) * a := by ring
      _ ≤ a ^ (2 * l + 1) * b ^ 2 := by gcongr
  -- The number of cells is the largest power of two that is at most `x ^ 2`.
  obtain ⟨J, hJ, hJ'⟩ := exists_nat_pow_near (one_le_pow₀ hx1 : 1 ≤ x ^ 2) one_lt_two
  obtain ⟨f, hf, hfD, hfP⟩ := exists_partitioning_polynomials_plane P J
  have hD : ((∑ j, (f j).totalDegree : ℕ) : ℝ) ≤ 6 * x := by
    refine hfD.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (le_trans ?_ hJ)
    rw [← Real.rpow_mul_natCast two_pos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have hM : ((#P / 2 ^ J : ℕ) : ℝ) ≤ 2 * (b ^ 2 / a) := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity), hP]
    calc a ^ (2 * l + 1) = b ^ 2 / a * x ^ 2 := by rw [hxdef]; field_simp; ring
      _ ≤ b ^ 2 / a * 2 ^ (J + 1) := by gcongr
      _ = 2 * (b ^ 2 / a) * 2 ^ J := by ring
  refine le_trans ?_ (balance_le ha hb hxb hx1 hxa hD hM)
  rw [← hP, ← hΓcard]
  refine (Nat.cast_le.2 (incidences_le_of_ncard_inter_signClass_le hΓ h hf rfl hfP)).trans ?_
  push_cast [Nat.add_sub_cancel]
  gcongr
  exact Nat.cast_div_le.trans (by push_cast; rfl)

/-- The incidence bound for `l + 1` degrees of freedom, with the numbers of points and of members
written as `(2 * l + 1)`-th powers. -/
private theorem incidences_le_of_eq_pow (hΓ : ∀ γ ∈ Γ, IsLine γ ∨ IsCircle γ) {l : ℕ}
    (h : HasDegreesOfFreedom Γ (l + 1) s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hP : (#P : ℝ) = a ^ (2 * l + 1)) (hΓcard : (#Γ : ℝ) = b ^ (2 * l + 1)) :
    (incidences P Γ : ℝ) ≤ (13 * (l + 1) + (2 ^ (l + 1) + 81) * s) *
      (a ^ (l + 1) * b ^ (2 * l) + a ^ (2 * l + 1) + b ^ (2 * l + 1)) := by
  rcases lt_or_ge (b ^ 2) a with hab | hab
  · exact incidences_le_of_sq_lt h ha hb hP hΓcard hab
  rcases lt_or_ge (a ^ (l + 1)) b with hba | hba
  · exact incidences_le_of_pow_lt h ha hb hP hΓcard hba
  exact incidences_le_of_le_sq_of_le_pow hΓ h ha hb hP hΓcard hab hba

/-- **The incidence theorem of Pach and Sharir** for lines and circles. Let `Γ` be a finite set of
lines and circles of the Euclidean plane with `k` degrees of freedom and multiplicity `s`. Then the
number of incidences between a set of `m` points and the `n` members of `Γ` is at most a constant
that depends only on `k` and `s` times `m ^ (k / (2 * k - 1)) * n ^ ((2 * k - 2) / (2 * k - 1)) +
m + n`. No attempt is made to optimise the constant. -/
theorem incidences_le_of_hasDegreesOfFreedom (h : HasDegreesOfFreedom Γ k s)
    (hΓ : ∀ γ ∈ Γ, (∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) = γ) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ sphere c r = γ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (incidences P Γ : ℝ) ≤ (13 * k + (2 ^ k + 81) * s) *
      ((#P : ℝ) ^ ((k : ℝ) / (2 * k - 1)) * (#Γ : ℝ) ^ ((2 * k - 2 : ℝ) / (2 * k - 1)) +
        #P + #Γ) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · rw [incidences_empty_left, Nat.cast_zero]; positivity
  rcases Γ.eq_empty_or_nonempty with rfl | hΓne
  · rw [incidences_empty_right, Nat.cast_zero]; positivity
  rcases k with _ | l
  · have key : (incidences P Γ : ℝ) ≤ s * #P := by
      exact_mod_cast (incidences_le_mul_card_add_mul_pow_mul_card P Γ (k := 0)
        (fun T _ hT => h.encard_setOf_forall_mem_le T hT) le_rfl).trans_eq (by simp)
    refine key.trans ?_
    gcongr
    · norm_num; linarith [Nat.cast_nonneg (α := ℝ) s]
    · have : (0 : ℝ) ≤ (#P : ℝ) ^ (((0 : ℕ) : ℝ) / (2 * (0 : ℕ) - 1)) *
        (#Γ : ℝ) ^ ((2 * (0 : ℕ) - 2 : ℝ) / (2 * (0 : ℕ) - 1)) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) #Γ]
  have hm : (0 : ℝ) < #P := Nat.cast_pos.2 hP.card_pos
  have hn : (0 : ℝ) < #Γ := Nat.cast_pos.2 hΓne.card_pos
  have hroot {y : ℝ} (hy : 0 < y) : (y ^ ((2 * l + 1 : ℕ) : ℝ)⁻¹) ^ (2 * l + 1) = y :=
    Real.rpow_inv_natCast_pow hy.le (by omega)
  have key := incidences_le_of_eq_pow hΓ h (Real.rpow_pos_of_pos hm _)
    (Real.rpow_pos_of_pos hn _) (hroot hm).symm (hroot hn).symm
  rw [hroot hm, hroot hn, ← Real.rpow_mul_natCast hm.le, ← Real.rpow_mul_natCast hn.le] at key
  convert key using 6 <;> push_cast <;> ring_nf

/-- **The Szemerédi–Trotter theorem**: `m` points and `n` lines of the Euclidean plane have at most
`111 * (m ^ (2 / 3) * n ^ (2 / 3) + m + n)` incidences. A line is an affine subspace whose direction
has dimension one. -/
theorem incidences_le_of_finrank_direction_eq_one (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    (incidences P L : ℝ) ≤
      111 * ((#P : ℝ) ^ (2 / 3 : ℝ) * (#L : ℝ) ^ (2 / 3 : ℝ) + #P + #L) := by
  classical
  let e : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↪ Set (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun ℓ => ℓ, SetLike.coe_injective⟩
  have he : incidences P (L.map e) = incidences P L := by
    simpa using incidences_map (.refl _) e P L fun p _ ℓ _ => Iff.rfl
  have h : HasDegreesOfFreedom (L.map e) 2 1 := by
    refine hasDegreesOfFreedom_two_one_iff.2 ?_
    simp only [forall_mem_map]
    exact fun ℓ hℓ ℓ' hℓ' hne => hasDegreesOfFreedom_two_one_iff.1
      (hasDegreesOfFreedom_two_one_of_finrank_direction_eq_one L hL) ℓ hℓ ℓ' hℓ'
      (ne_of_apply_ne e hne)
  have key := incidences_le_of_hasDegreesOfFreedom h
    (forall_mem_map.2 fun ℓ hℓ => .inl ⟨ℓ, hL ℓ hℓ, rfl⟩) P
  rw [he, card_map] at key
  norm_num at key ⊢
  exact key

end Finset
