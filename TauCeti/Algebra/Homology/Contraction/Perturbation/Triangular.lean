/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import TauCeti.Order.LTSeries.Basic
public import TauCeti.RingTheory.Idempotents.Triangular

/-!
# The perturbation lemma for strictly triangular perturbations

A cube of chain complexes is a module `M = ⨁_ε M_ε` indexed by the vertices `ε` of a cube, the
subsets `I = Finset (Fin n)` ordered by inclusion, with a differential `dM + δ`: the internal
differentials `dM` of the vertices together with the arrows `δ` of the cube, each of which goes
from a vertex `ε` to a vertex `ε' > ε`. If every vertex is contracted onto a smaller complex,
homological perturbation transfers the arrows of the cube to the contracted vertices. This file
proves that the transfer is a finite computation along strictly increasing paths of the cube.
Nothing about cubes is used beyond the order: we work with any finite preordered set
`I`.

The summands are recorded by complete families of orthogonal idempotents `eM` of `M` and `eN` of
`N`. Let `c` be a special contraction of `(M, dM)` onto `(N, dN)` which is diagonal: its
homotopy `h` commutes with every `eM k`, and its inclusion `i` and projection `p` intertwine
`eN k` with `eM k`. Let `δ` be strictly triangular: its component `eM j * δ * eM i` vanishes
unless `i < j` (`TauCeti.IsStrictlyTriangular`). Then:

* `δ h` is strictly triangular, hence nilpotent, so `1 + δ h` is invertible
  (`TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular`).
  This is the invertibility hypothesis of the basic perturbation lemma
  `TauCeti.LinearSpecialContraction.perturb`, which applies to `δ` once moreover
  `(dM + δ)² = dM²`, for instance when `dM` and `dM + δ` are both differentials;
* the perturbation operator `X = (1 + δ h)⁻¹ δ` is the finite sum
  `∑_{k < #I} (-1)ᵏ (δ h)ᵏ δ`
  (`TauCeti.LinearSpecialContraction.perturbationSeries_eq_sum_of_isStrictlyTriangular`);
* its components satisfy the recursion
  `X_{ji} = δ_{ji} - ∑_{i < k < j} δ_{jk} h X_{ki}`
  (`TauCeti.LinearSpecialContraction.mul_perturbationSeries_mul_eq_sub_sum`), where
  `X_{ji} = eM j * X * eM i`, and its mirror image
  `X_{ji} = δ_{ji} - ∑_{i < k < j} X_{jk} h δ_{ki}`
  (`TauCeti.LinearSpecialContraction.mul_perturbationSeries_mul_eq_sub_sum_mul`);
* unrolled, `X_{ji}` is the sum, over the strictly increasing chains
  `i = k₀ < k₁ < ⋯ < k_m = j`, of the signed products
  `(-1)^(m-1) δ_{k_m k_{m-1}} h ⋯ h δ_{k₁ k₀}` (`TauCeti.chainProduct`), the chains being the
  `LTSeries` of the index set from `i` to `j`
  (`TauCeti.LinearSpecialContraction.mul_perturbationSeries_mul_eq_sum_chainProduct`);
* the transferred differential `dN + p X i` agrees with `dN` except on the strictly increasing
  components, where its component from `i` to `j` adds `p X_{ji} i`
  (`TauCeti.LinearSpecialContraction.isStrictlyTriangular_perturbedDifferential_sub` and
  `TauCeti.LinearSpecialContraction.comp_perturbedDifferential_comp`). If `dM` is diagonal then so
  is `dN` (`TauCeti.LinearContraction.comp_dN_eq_dN_comp`), so the transferred structure is
  again a cube with the vertex differentials `dN`;
* when `(dM + δ)² = dM²`, so that the perturbed contraction exists, its inclusion, projection
  and homotopy differ from those of `c` only in strictly increasing components
  (`TauCeti.LinearSpecialContraction.comp_perturb_incl_comp_of_not_lt` and its two companions), so
  the perturbed contraction is again diagonal up to strictly increasing terms.

The invertibility, the finite series, the component recursion and the components of the
transferred differential hold for every strictly triangular `δ`; only the statements about the
perturbed contraction need `(dM + δ)² = dM²`. Neither `dM` nor `dN` needs to be diagonal for
these statements, and only `eM` is required to be a complete family of orthogonal idempotents;
`eN` only enters through the intertwining hypotheses.

## References

* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra II*, Illinois Journal of Mathematics 35 (1991), 357--373.
* M. Crainic, *On the perturbation lemma, and deformations*, Section 2.
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (homological perturbation of hypercubes of chain complexes).
-/

public section

open Finset

namespace TauCeti

/-! ### Signed products along chains -/

section ChainProduct

variable {A I : Type*} [Ring A] (e : I → A) (δ h : A)

/-- The **signed product along a chain**. For a list `[k₀, k₁, …, k_m]` with `m ≥ 1`, read as the
path `k₀ → k₁ → ⋯ → k_m`, this is

`(-1)^(m-1) (e k_m * δ * e k_{m-1}) * h * ⋯ * h * (e k₁ * δ * e k₀)`,

the components of `δ` along the steps of the path, in the order in which they compose, separated by
`h`. Lists with fewer than two entries give `0`. For a strictly triangular perturbation `δ` of a
diagonal contraction with homotopy `h`, these are the terms of the perturbation operator along the
strictly increasing chains
(`TauCeti.LinearSpecialContraction.mul_perturbationSeries_mul_eq_sum_chainProduct`). -/
def chainProduct : List I → A
  | [a, b] => e b * δ * e a
  | a :: b :: c :: l => -(chainProduct (b :: c :: l) * h * (e b * δ * e a))
  | _ => 0

@[simp]
theorem chainProduct_nil : chainProduct e δ h [] = 0 := by
  simp [chainProduct]

@[simp]
theorem chainProduct_singleton (a : I) : chainProduct e δ h [a] = 0 := by
  simp [chainProduct]

/-- Along a single step `a → b`, the signed product is the component `e b * δ * e a`. -/
@[simp]
theorem chainProduct_pair (a b : I) : chainProduct e δ h [a, b] = e b * δ * e a := by
  simp [chainProduct]

/-- A path of length at least two is its first step followed, through `h` and with a change of
sign, by the rest of the path. -/
@[simp]
theorem chainProduct_cons_cons_cons (a b c : I) (l : List I) :
    chainProduct e δ h (a :: b :: c :: l) =
      -(chainProduct e δ h (b :: c :: l) * h * (e b * δ * e a)) := by
  simp [chainProduct]

/-- The recursion for the signed product along a path with at least one step, in one formula:
the first step alone if it is the whole path, minus the rest of the path composed through `h` with
the first step. The second term vanishes for a path of one step, since the rest of the path is a
single vertex. -/
theorem chainProduct_cons_cons (a b : I) (l : List I) :
    chainProduct e δ h (a :: b :: l) =
      (if l = [] then e b * δ * e a else 0) -
        chainProduct e δ h (b :: l) * h * (e b * δ * e a) := by
  cases l <;> simp [sub_eq_neg_add]

end ChainProduct

end TauCeti

namespace TauCeti.LinearSpecialContraction

variable {R M N I : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)
  (δ : Module.End R M) {eM : I → Module.End R M} {eN : I → Module.End R N}

/-! ### The perturbation operator of a strictly triangular perturbation -/

section PerturbationSeries

variable [Preorder I] [Fintype I] (he : CompleteOrthogonalIdempotents eM)
  (hh : ∀ k, Commute (eM k) c.homotopy) (hδ : IsStrictlyTriangular eM δ)
include he hh hδ

/-- **Invertibility for strictly triangular perturbations.** If the homotopy of `c` commutes with
a complete family of orthogonal idempotents indexed by a finite preordered set and `δ` is strictly
triangular, then `δ h` is nilpotent and `1 + δ h` is invertible. This is the invertibility
hypothesis of the basic perturbation lemma `LinearSpecialContraction.perturb`, which applies to `δ`
when moreover `(dM + δ)² = dM²`. -/
theorem isUnit_one_add_mul_homotopy_of_isStrictlyTriangular : IsUnit (1 + δ * c.homotopy) :=
  (hδ.mul_of_forall_commute hh).isUnit_one_add he

/-- **The perturbation operator of a strictly triangular perturbation is a finite sum.** It is the
geometric series `∑_{k < #I} (-1)ᵏ (δ h)ᵏ δ`, truncated at the cardinality of the index set. -/
theorem perturbationSeries_eq_sum_of_isStrictlyTriangular :
    c.perturbationSeries δ =
      ∑ k ∈ range (Fintype.card I), (-(δ * c.homotopy)) ^ k * δ := by
  have hu : (δ * c.homotopy) ^ Fintype.card I = 0 :=
    (hδ.mul_of_forall_commute hh).pow_card_eq_zero he
  ext z : 1
  rw [c.perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero δ
      (c.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular δ he hh hδ)
      (by rw [hu, LinearMap.zero_apply]), LinearMap.sum_apply]
  simp only [mul_apply_eq_comp]

/-- The perturbation operator of a strictly triangular perturbation is strictly triangular. -/
theorem isStrictlyTriangular_perturbationSeries :
    IsStrictlyTriangular eM (c.perturbationSeries δ) := by
  rw [c.perturbationSeries_eq_sum_of_isStrictlyTriangular δ he hh hδ]
  have hk (k : ℕ) : IsStrictlyTriangular eM ((-(δ * c.homotopy)) ^ k * δ) := by
    induction k with
    | zero => rwa [pow_zero, one_mul]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hδ.mul_of_forall_commute hh).neg.mul he ih
  exact IsStrictlyTriangular.sum fun k _ ↦ hk k

omit [Preorder I] [Fintype I] he hδ in
/-- A fixed-point equation `Y = δ - a h b`, read off at the components through the intermediate
summands `k ∈ s`: if the component `(a h b)_{ji}` is the sum over `k ∈ s` of `a_{jk} (h b)_{ki}`,
then `Y_{ji} = δ_{ji} - ∑_{k ∈ s} a_{jk} h b_{ki}`. -/
private theorem mul_mul_eq_sub_sum_of_eq_sub_mul {Y a b : Module.End R M} (s : Finset I) (i j : I)
    (hY : Y = δ - a * (c.homotopy * b))
    (hs : eM j * (a * (c.homotopy * b)) * eM i =
      ∑ k ∈ s, eM j * a * eM k * (eM k * (c.homotopy * b) * eM i)) :
    eM j * Y * eM i =
      eM j * δ * eM i - ∑ k ∈ s, eM j * a * eM k * c.homotopy * (eM k * b * eM i) := by
  rw [hY, mul_sub, sub_mul, hs]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc (eM k), (hh k).eq]
  simp only [mul_assoc]

/-- The fixed-point equation `X = δ - δ h X` of the perturbation operator, in the ring of
endomorphisms. -/
private theorem perturbationSeries_eq_sub_mul_mul :
    c.perturbationSeries δ = δ - δ * (c.homotopy * c.perturbationSeries δ) := by
  have h := c.comp_homotopy_comp_perturbationSeries δ
    (c.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular δ he hh hδ)
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at h
  rw [h, sub_sub_cancel]

/-- The fixed-point equation `X = δ - X h δ` of the perturbation operator, in the ring of
endomorphisms. -/
private theorem perturbationSeries_eq_sub_mul :
    c.perturbationSeries δ = δ - c.perturbationSeries δ * (c.homotopy * δ) := by
  have h := c.perturbationSeries_comp_homotopy_comp δ
    (c.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular δ he hh hδ)
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at h
  rw [h, sub_sub_cancel]

/-- **The components of the perturbation operator along strictly increasing paths.** The
component `X_{ji} = eM j * X * eM i` of the perturbation operator is determined by the components
of `δ` and the components `X_{ki}` with `i < k < j`:

`X_{ji} = δ_{ji} - ∑_{i < k < j} δ_{jk} h X_{ki}`.

Unrolling this recursion, `X_{ji}` is the sum over the strictly increasing chains
`i = k₀ < k₁ < ⋯ < k_m = j` of `(-1)^(m-1) δ_{k_m k_{m-1}} h ⋯ h δ_{k₁ k₀}`
(`TauCeti.LinearSpecialContraction.mul_perturbationSeries_mul_eq_sum_chainProduct`). -/
theorem mul_perturbationSeries_mul_eq_sub_sum [LocallyFiniteOrder I] (i j : I) :
    eM j * c.perturbationSeries δ * eM i =
      eM j * δ * eM i -
        ∑ k ∈ Ioo i j, eM j * δ * eM k * c.homotopy * (eM k * c.perturbationSeries δ * eM i) :=
  c.mul_mul_eq_sub_sum_of_eq_sub_mul δ hh _ i j (c.perturbationSeries_eq_sub_mul_mul δ he hh hδ)
    (hδ.mul_mul_mul_eq_sum_Ioo he
      ((c.isStrictlyTriangular_perturbationSeries δ he hh hδ).mul_of_forall_commute_left hh) i j)

/-- The component `X_{ji}` of the perturbation operator through the intermediate summands `k`:
`X_{ji} = δ_{ji} - ∑_k X_{jk} h δ_{ki}`. -/
private theorem mul_perturbationSeries_mul_eq_sub_sum_univ (i j : I) :
    eM j * c.perturbationSeries δ * eM i =
      eM j * δ * eM i -
        ∑ k, eM j * c.perturbationSeries δ * eM k * c.homotopy * (eM k * δ * eM i) :=
  c.mul_mul_eq_sub_sum_of_eq_sub_mul δ hh _ i j (c.perturbationSeries_eq_sub_mul δ he hh hδ)
    (he.mul_mul_mul_eq_sum _ _ i j)

/-- **The components of the perturbation operator along strictly increasing paths, recursing
from the source.** The component `X_{ji}` is determined by the components of `δ` and the
components `X_{jk}` with `i < k < j`:

`X_{ji} = δ_{ji} - ∑_{i < k < j} X_{jk} h δ_{ki}`.

This is the mirror image of
`TauCeti.LinearSpecialContraction.mul_perturbationSeries_mul_eq_sub_sum`, which peels off the last
step of a path rather than the first. -/
theorem mul_perturbationSeries_mul_eq_sub_sum_mul [LocallyFiniteOrder I] (i j : I) :
    eM j * c.perturbationSeries δ * eM i =
      eM j * δ * eM i -
        ∑ k ∈ Ioo i j, eM j * c.perturbationSeries δ * eM k * c.homotopy * (eM k * δ * eM i) :=
  c.mul_mul_eq_sub_sum_of_eq_sub_mul δ hh _ i j (c.perturbationSeries_eq_sub_mul δ he hh hδ)
    ((c.isStrictlyTriangular_perturbationSeries δ he hh hδ).mul_mul_mul_eq_sum_Ioo he
      (hδ.mul_of_forall_commute_left hh) i j)

/-- **The perturbation operator as a sum over strictly increasing chains.** The component
`X_{ji} = eM j * X * eM i` of the perturbation operator is the sum, over the strictly increasing
chains `i = k₀ < k₁ < ⋯ < k_m = j` of the index set, of the signed products

`(-1)^(m-1) δ_{k_m k_{m-1}} h δ_{k_{m-1} k_{m-2}} h ⋯ h δ_{k₁ k₀}`

(`TauCeti.chainProduct`), where `δ_{lk} = eM l * δ * eM k`. The chain of length zero, present when
`i = j`, contributes nothing. -/
theorem mul_perturbationSeries_mul_eq_sum_chainProduct [DecidableEq I] [DecidableLT I] (i j : I) :
    eM j * c.perturbationSeries δ * eM i =
      ∑ p : LTSeries I with p.head = i ∧ p.last = j, chainProduct eM δ c.homotopy p.toList := by
  induction i using WellFoundedGT.induction with
  | _ i ih =>
  set h := c.homotopy
  -- Peel off the first step of each chain: a chain from `i` to `j` is `i` followed by a chain from
  -- some `k > i` to `j`.
  rw [LTSeries.sum_toList_eq_sum_cons _ (chainProduct_singleton eM δ h)]
  have hcons (q : LTSeries I) : chainProduct eM δ h (i :: q.toList) =
      (if q.length = 0 then eM q.head * δ * eM i else 0) -
        chainProduct eM δ h q.toList * h * (eM q.head * δ * eM i) := by
    have hq := List.cons_head_tail q.toList_ne_nil
    rw [RelSeries.head_toList] at hq
    rw [← hq, chainProduct_cons_cons, hq]
    congr 2
    simp [← List.length_eq_zero_iff]
  simp only [hcons, Finset.sum_sub_distrib]
  rw [c.mul_perturbationSeries_mul_eq_sub_sum_univ δ he hh hδ]
  congr 1
  · -- The chains of length one: only `i < j` itself, which is the component `δ_{ji}`.
    rw [Finset.sum_eq_single (RelSeries.singleton _ j)]
    · simp
    · intro q hq hqj
      split_ifs with hq0
      · exact (hqj (by rw [RelSeries.eq_singleton_last q hq0, (Finset.mem_filter.1 hq).2.2])).elim
      · rfl
    · intro hj
      simp only [Finset.mem_filter, Finset.mem_univ, RelSeries.head_singleton,
        RelSeries.last_singleton, and_true, true_and] at hj
      simp [hδ.mul_mul_eq_zero hj]
  · -- The longer chains: group them by their second vertex `k` and use the induction hypothesis.
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : LTSeries I ↦ q.head)
      (t := Finset.univ.filter (i < ·)) (fun q hq ↦ by simpa using (Finset.mem_filter.1 hq).2.1)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (¬i < ·)) fun k hk ↦ by
      rw [hδ.mul_mul_eq_zero (Finset.mem_filter.1 hk).2, mul_zero], add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ih k (Finset.mem_filter.1 hk).2, Finset.sum_mul, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun q hq ↦ ?_
    · have hik := (Finset.mem_filter.1 hk).2
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      aesop
    · rw [(Finset.mem_filter.1 hq).2.2]

end PerturbationSeries

/-! ### The transferred differential -/

section Retract

variable (hincl : ∀ k, c.incl ∘ₗ eN k = eM k ∘ₗ c.incl)
  (hproj : ∀ k, eN k ∘ₗ c.proj = c.proj ∘ₗ eM k)
include hincl hproj

/-- The component of the transferred differential `dN + p X i` from `i` to `j` is the component
of `dN` plus the compression of the component `X_{ji}` of the perturbation operator. -/
theorem comp_perturbedDifferential_comp (i j : I) :
    eN j ∘ₗ c.perturbedDifferential δ ∘ₗ eN i =
      eN j ∘ₗ dN ∘ₗ eN i +
        c.proj ∘ₗ (eM j * c.perturbationSeries δ * eM i) ∘ₗ c.incl := by
  rw [perturbedDifferential_def, LinearMap.add_comp, LinearMap.comp_add,
    c.comp_proj_comp_comp_incl_comp hincl hproj]

variable [Preorder I] [Fintype I] (he : CompleteOrthogonalIdempotents eM)
  (hh : ∀ k, Commute (eM k) c.homotopy) (hδ : IsStrictlyTriangular eM δ)
include he hh hδ

/-- **The transferred arrows are strictly triangular.** For a strictly triangular perturbation of
a diagonal contraction, the transferred differential `dN + p X i` differs from `dN` by a strictly
triangular endomorphism of the retract. -/
theorem isStrictlyTriangular_perturbedDifferential_sub :
    IsStrictlyTriangular eN (c.perturbedDifferential δ - dN) := by
  refine isStrictlyTriangular_iff.2 fun i j h ↦ ?_
  rw [perturbedDifferential_def, add_sub_cancel_left, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, LinearMap.comp_assoc, c.comp_proj_comp_comp_incl_comp hincl hproj,
    (c.isStrictlyTriangular_perturbationSeries δ he hh hδ).mul_mul_eq_zero h, LinearMap.zero_comp,
    LinearMap.comp_zero]

/-- Away from the strictly increasing components, and in particular on the diagonal, the
transferred differential agrees with `dN`. -/
theorem comp_perturbedDifferential_comp_of_not_lt {i j : I} (h : ¬i < j) :
    eN j ∘ₗ c.perturbedDifferential δ ∘ₗ eN i = eN j ∘ₗ dN ∘ₗ eN i := by
  rw [c.comp_perturbedDifferential_comp δ hincl hproj,
    (c.isStrictlyTriangular_perturbationSeries δ he hh hδ).mul_mul_eq_zero h, LinearMap.zero_comp,
    LinearMap.comp_zero, add_zero]

variable (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM)

omit hproj in
/-- Away from the strictly increasing components, the perturbed inclusion `i - h X i` agrees with
the inclusion of `c`. -/
theorem comp_perturb_incl_comp_of_not_lt {i j : I} (h : ¬i < j) :
    eM j ∘ₗ (c.perturb δ hsq
        (c.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular δ he hh hδ)).incl ∘ₗ eN i =
      eM j ∘ₗ c.incl ∘ₗ eN i := by
  have hX := (c.isStrictlyTriangular_perturbationSeries δ he hh hδ).mul_mul_eq_zero h
  have hjh (f : N →ₗ[R] M) : eM j ∘ₗ c.homotopy ∘ₗ f = c.homotopy ∘ₗ eM j ∘ₗ f := by
    rw [← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, (hh j).eq, Module.End.mul_eq_comp,
      LinearMap.comp_assoc]
  -- Push the idempotents inwards to the component `eM j * X * eM i`, which vanishes.
  have key : eM j ∘ₗ (c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.incl) ∘ₗ eN i =
      c.homotopy ∘ₗ (eM j * c.perturbationSeries δ * eM i) ∘ₗ c.incl := by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, hincl, hjh]
  rw [perturb_incl, LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_self, key, hX,
    LinearMap.zero_comp, LinearMap.comp_zero]

omit hincl in
/-- Away from the strictly increasing components, the perturbed projection `p - p X h` agrees with
the projection of `c`. -/
theorem comp_perturb_proj_comp_of_not_lt {i j : I} (h : ¬i < j) :
    eN j ∘ₗ (c.perturb δ hsq
        (c.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular δ he hh hδ)).proj ∘ₗ eM i =
      eN j ∘ₗ c.proj ∘ₗ eM i := by
  have hX := (c.isStrictlyTriangular_perturbationSeries δ he hh hδ).mul_mul_eq_zero h
  have hpj (f : M →ₗ[R] M) : eN j ∘ₗ c.proj ∘ₗ f = c.proj ∘ₗ eM j ∘ₗ f := by
    rw [← LinearMap.comp_assoc, hproj, LinearMap.comp_assoc]
  have hhi : c.homotopy ∘ₗ eM i = eM i ∘ₗ c.homotopy := by
    rw [← Module.End.mul_eq_comp, ← (hh i).eq, Module.End.mul_eq_comp]
  -- Push the idempotents inwards to the component `eM j * X * eM i`, which vanishes.
  have key : eN j ∘ₗ (c.proj ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy) ∘ₗ eM i =
      c.proj ∘ₗ (eM j * c.perturbationSeries δ * eM i) ∘ₗ c.homotopy := by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, hhi, hpj]
  rw [perturb_proj, LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_self, key, hX,
    LinearMap.zero_comp, LinearMap.comp_zero]

omit hincl hproj in
/-- Away from the strictly increasing components, the perturbed homotopy `h - h X h` agrees with
the homotopy of `c`. -/
theorem comp_perturb_homotopy_comp_of_not_lt {i j : I} (h : ¬i < j) :
    eM j ∘ₗ (c.perturb δ hsq
        (c.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular δ he hh hδ)).homotopy ∘ₗ eM i =
      eM j ∘ₗ c.homotopy ∘ₗ eM i := by
  have hX := (c.isStrictlyTriangular_perturbationSeries δ he hh hδ).mul_mul_eq_zero h
  rw [perturb_homotopy, LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_self]
  simp only [← Module.End.mul_eq_comp]
  -- Push the idempotents inwards to the component `eM j * X * eM i`, which vanishes.
  calc eM j * (c.homotopy * (c.perturbationSeries δ * c.homotopy) * eM i)
      = c.homotopy * (eM j * c.perturbationSeries δ * eM i) * c.homotopy := by
        simp only [mul_assoc, (hh j).left_comm, ← (hh i).eq]
    _ = 0 := by rw [hX, mul_zero, zero_mul]

end Retract

end TauCeti.LinearSpecialContraction
