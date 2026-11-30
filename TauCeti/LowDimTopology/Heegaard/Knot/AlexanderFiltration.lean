/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.Flavor
public import TauCeti.LowDimTopology.Heegaard.Knot.Minus

/-!
# The Alexander filtration of `CF⁻` and its associated graded complex `CFK⁻`

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram of a knot `K` in a closed
three-manifold `Y`, recorded by region incidence data `H : TauCeti.HeegaardRegionSystem` in which
two basepoints `w` and `z` are singled out, and let `A` be an Alexander grading of its generators:
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`. The minus complex `CF⁻(Y)` of
the diagram pointed at `w` alone is the free `𝔽₂[U]`-module on the generators, whose differential
counts the nonnegative domains of Maslov index one with weight `U ^ n_w(D)`, whatever their
multiplicity at `z`.

Placing the chain `U ^ k x` in Alexander level `A(x) - k`, the chains all of whose terms lie in
levels at most `a` form an `𝔽₂[U]`-submodule `F_a`
(`TauCeti.HeegaardRegionSystem.knotMinusAlexanderFiltration`); these increase with `a`, exhaust the
chains and meet in zero. A term `U ^ k y` of the differential of `x` comes from a domain with
`n_w = k`, so that its level is `A(y) - k = A(x) - n_z ≤ A(x)`: **the differential of `CF⁻` is
filtered**
(`TauCeti.HeegaardRegionSystem.minusDifferential_withBasepoints_mem_knotMinusAlexanderFiltration`).
The terms that keep the level are exactly those of the domains with `n_z = 0`, which the minus knot
differential `∂_K⁻` (`TauCeti.HeegaardRegionSystem.knotMinusDifferential`) counts, so on `F_a` the
two differentials differ by chains in `F_{a - 1}`
(`TauCeti.HeegaardRegionSystem.minusDifferential_withBasepoints_sub_knotMinusDifferential_mem`).

**The associated graded complex is `CFK⁻`.** The quotient `F_a ⧸ F_{a - 1}`
(`TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedPiece`) is identified, over `𝔽₂`, with the
chains of `CFK⁻` of Alexander degree `a`
(`TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedEquiv`), by keeping the terms of level
exactly `a`, and under this identification the differential that the filtered differential of
`CF⁻` induces on `F_a ⧸ F_{a - 1}`
(`TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedDifferential`) is the minus knot
differential (`knotMinusAlexanderGradedEquiv_knotMinusAlexanderGradedDifferential`).
So the filtered differential, which counts the domains with any multiplicity at `z` and weights
their multiplicity at `w`, is not its associated graded differential, which keeps only the domains
with `n_z = 0`. This is the minus counterpart of the Alexander filtration of `CF̂(Y)`, whose
associated graded differential is the hat knot differential
(`IsAlexanderFunction.hatDifferential_withBasepoints_sub_hatDifferential_mem_supported`).

**The second filtration of `CFK^∞`.** The subcomplex `C{i ≤ 0}` of the knot complex `CFK^∞` is
identified with `CF⁻(Y)` by forgetting the second index
(`TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv`), the cell `[x, i, j]` going to
`U ^ (-i) x`. On `CFK^∞` the second index is `j = A(x) + i`, the level of `U ^ (-i) x`, so this
identification carries the chains of `C{i ≤ 0}` over the levels `j ≤ a` onto `F_a`
(`TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv_mem_knotMinusAlexanderFiltration_iff`): the
Alexander filtration of `CF⁻` is the filtration of `C{i ≤ 0}` by `j`.

As for the other differentials of `TauCeti.HeegaardRegionSystem`, these are counts of domains rather
than of holomorphic disks, and `∂ ∘ ∂ = 0` is not proved here; it is carried as a hypothesis where
it is used.

## Main definitions

* `TauCeti.HeegaardRegionSystem.knotMinusAlexanderFiltration`: the Alexander filtration `F_a` of
  `CF⁻`.
* `TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedPiece`: the quotient `F_a ⧸ F_{a - 1}`.
* `TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedEquiv`: its identification with the chains
  of `CFK⁻` of Alexander degree `a`.
* `TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedDifferential`: the differential induced on
  `F_a ⧸ F_{a - 1}` by the minus differential of the diagram pointed at `w`.

## Main results

* `TauCeti.HeegaardRegionSystem.iSup_knotMinusAlexanderFiltration` and
  `TauCeti.HeegaardRegionSystem.iInf_knotMinusAlexanderFiltration`: the filtration is exhaustive
  and separated.
* `TauCeti.HeegaardRegionSystem.minusDifferential_withBasepoints_mem_knotMinusAlexanderFiltration`:
  the minus differential of the diagram pointed at `w` preserves the filtration.
* `TauCeti.HeegaardRegionSystem.minusDifferential_withBasepoints_sub_knotMinusDifferential_mem`:
  on `F_a` it agrees with the minus knot differential modulo `F_{a - 1}`.
* `TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedEquiv_knotMinusAlexanderGradedDifferential`:
  the associated graded complex is `CFK⁻`.
* `TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv_mem_knotMinusAlexanderFiltration_iff`: the
  filtration is the filtration of `C{i ≤ 0} ⊆ CFK^∞` by the second index.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §3 (the filtration of `CF⁻` and
  `CF^∞` by the knot, the complex `CFK^∞` and its subquotients).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical
  Surveys and Monographs 208, 2015, Appendix A (filtered complexes and their associated graded
  complexes) and Chapter 13 (the filtered grid complex, whose associated graded is `GC⁻`).
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {A : H.Generator → ℤ}

section Filtration

variable (H A) in
/-- The **Alexander filtration** of `CF⁻`, the free `𝔽₂[U]`-module on the generators, for an
Alexander grading `A` of the generators: the level `F_a` consists of the chains all of whose terms
`U ^ k x` have `A(x) - k ≤ a`. -/
def knotMinusAlexanderFiltration (a : ℤ) :
    Submodule (ZMod 2)[X] (H.Generator →₀ (ZMod 2)[X]) where
  carrier := {c | ∀ x (k : ℕ), (c x).coeff k ≠ 0 → A x - k ≤ a}
  zero_mem' := by simp
  add_mem' {c d} hc hd x k hk := by
    rw [Finsupp.add_apply, coeff_add] at hk
    by_cases h : (c x).coeff k = 0
    · exact hd x k (by simpa [h] using hk)
    · exact hc x k h
  smul_mem' p c hc x k hk := by
    rw [Finsupp.smul_apply, smul_eq_mul, coeff_mul] at hk
    obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have := hc x j (right_ne_zero_of_mul hne)
    rw [Finset.mem_antidiagonal] at hij
    omega

/-- A chain lies in the level `F_a` of the Alexander filtration exactly when each of its terms
`U ^ k x` has `A(x) - k ≤ a`. -/
@[simp]
theorem mem_knotMinusAlexanderFiltration_iff {a : ℤ} {c : H.Generator →₀ (ZMod 2)[X]} :
    c ∈ H.knotMinusAlexanderFiltration A a ↔ ∀ x (k : ℕ), (c x).coeff k ≠ 0 → A x - k ≤ a :=
  Iff.rfl

/-- The levels of the Alexander filtration increase. -/
theorem knotMinusAlexanderFiltration_mono : Monotone (H.knotMinusAlexanderFiltration A) :=
  fun _ _ hab _ hc x k hk => (hc x k hk).trans hab

/-- **`U` lowers the Alexander filtration by one.** -/
theorem X_smul_mem_knotMinusAlexanderFiltration {a : ℤ} {c : H.Generator →₀ (ZMod 2)[X]}
    (hc : c ∈ H.knotMinusAlexanderFiltration A a) :
    (X : (ZMod 2)[X]) • c ∈ H.knotMinusAlexanderFiltration A (a - 1) := by
  intro x k hk
  rw [Finsupp.smul_apply, smul_eq_mul] at hk
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [coeff_X_mul] at hk
    have := hc x k hk
    push_cast
    omega

/-- The chains of `CFK⁻` of Alexander degree `a` lie in the level `F_a` of the filtration. -/
theorem knotMinusAlexanderPiece_le_knotMinusAlexanderFiltration (a : ℤ) :
    H.knotMinusAlexanderPiece A a ≤ (H.knotMinusAlexanderFiltration A a).restrictScalars (ZMod 2) :=
  fun _ hc x k hk => (mem_knotMinusAlexanderPiece_iff.mp hc x k hk).le

/-- **The Alexander filtration is exhaustive.** -/
theorem iSup_knotMinusAlexanderFiltration : ⨆ a, H.knotMinusAlexanderFiltration A a = ⊤ := by
  refine eq_top_iff.mpr fun c _ => Submodule.mem_iSup_of_mem (∑ x ∈ c.support, |A x|) ?_
  intro x k hk
  have hx : x ∈ c.support := Finsupp.mem_support_iff.mpr fun h => hk (by simp [h])
  have := Finset.single_le_sum (fun y _ => abs_nonneg (A y)) hx
  have := le_abs_self (A x)
  omega

/-- **The Alexander filtration is separated.** -/
theorem iInf_knotMinusAlexanderFiltration : ⨅ a, H.knotMinusAlexanderFiltration A a = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun c hc => ?_
  ext x k
  by_contra hk
  have := (Submodule.mem_iInf _).mp hc (A x - k - 1) x k hk
  omega

/-- A map given by coefficients `coef x y` carries `F_a` into `F_b` when every term `U ^ j` of
`coef x y` lowers the Alexander level by at least `a - b`. -/
private theorem mem_knotMinusAlexanderFiltration_of_coeff
    {f : (H.Generator →₀ (ZMod 2)[X]) → H.Generator →₀ (ZMod 2)[X]}
    (coef : H.Generator → H.Generator → (ZMod 2)[X])
    (hf : ∀ c y, f c y = c.sum fun x p => p * coef x y) {a b : ℤ}
    (hcoef : ∀ x y (j : ℕ), (coef x y).coeff j ≠ 0 → A y - j + (a - b) ≤ A x)
    {c : H.Generator →₀ (ZMod 2)[X]} (hc : c ∈ H.knotMinusAlexanderFiltration A a) :
    f c ∈ H.knotMinusAlexanderFiltration A b := by
  intro y m hm
  rw [hf, Finsupp.sum, finsetSum_coeff] at hm
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_mul] at hx
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [Finset.mem_antidiagonal] at hij
  have := hc x i (left_ne_zero_of_mul hne)
  have := hcoef x y j (right_ne_zero_of_mul hne)
  omega

end Filtration

section AssociatedGraded

variable (H A) in
/-- The degree-`a` piece `F_a ⧸ F_{a - 1}` of the associated graded complex of the Alexander
filtration of `CF⁻`, with `F_{a - 1}` pulled back to the submodule `F_a`. -/
abbrev knotMinusAlexanderGradedPiece (a : ℤ) : Type _ := by
  -- Pin the additive group of the chains before the quotient instance search unfolds them.
  letI : AddCommGroup (H.Generator →₀ (ZMod 2)[X]) := inferInstance
  exact H.knotMinusAlexanderFiltration A a ⧸
    (H.knotMinusAlexanderFiltration A (a - 1)).comap (H.knotMinusAlexanderFiltration A a).subtype

-- The same pinned instance keeps the instance search for the quotient maps below small.
private noncomputable local instance : AddCommGroup (H.Generator →₀ (ZMod 2)[X]) := inferInstance

/-- The degree-`a` component of a chain for the Alexander grading of `CFK⁻`. -/
private noncomputable def topPart (a : ℤ) (c : H.Generator →₀ (ZMod 2)[X]) :
    H.Generator →₀ (ZMod 2)[X] :=
  DirectSum.decompose (H.monomialGrading fun x k => A x - k).piece c a

private theorem coeff_topPart (a : ℤ) (c : H.Generator →₀ (ZMod 2)[X]) (x : H.Generator)
    (k : ℕ) : (topPart (A := A) a c x).coeff k = if A x - k = a then (c x).coeff k else 0 :=
  coeff_decompose_monomialGrading c a x k

private theorem topPart_mem (a : ℤ) (c : H.Generator →₀ (ZMod 2)[X]) :
    topPart (A := A) a c ∈ H.knotMinusAlexanderPiece A a := by
  rw [mem_knotMinusAlexanderPiece_iff]
  intro x k hk
  by_contra h
  rw [coeff_topPart] at hk
  simp [h] at hk

/-- A chain of `F_a` differs from its degree-`a` component by a chain of `F_{a - 1}`. -/
private theorem sub_topPart_mem {a : ℤ} {c : H.Generator →₀ (ZMod 2)[X]}
    (hc : c ∈ H.knotMinusAlexanderFiltration A a) :
    c - topPart (A := A) a c ∈ H.knotMinusAlexanderFiltration A (a - 1) := by
  intro x k hk
  rw [Finsupp.sub_apply, coeff_sub, coeff_topPart] at hk
  by_cases h : A x - k = a
  · simp [h] at hk
  · have := hc x k (by simpa [h] using hk)
    omega

/-- The class in `F_a ⧸ F_{a - 1}` of a chain of `CFK⁻` of Alexander degree `a`. -/
private noncomputable def pieceToGraded (a : ℤ) :
    H.knotMinusAlexanderPiece A a →ₗ[ZMod 2] H.knotMinusAlexanderGradedPiece A a :=
  ((H.knotMinusAlexanderFiltration A (a - 1)).comap
    (H.knotMinusAlexanderFiltration A a).subtype).mkQ.restrictScalars (ZMod 2) ∘ₗ
      Submodule.inclusion (knotMinusAlexanderPiece_le_knotMinusAlexanderFiltration a)

private theorem pieceToGraded_apply (a : ℤ) (c : H.knotMinusAlexanderPiece A a) :
    pieceToGraded a c = Submodule.Quotient.mk
      (⟨c, knotMinusAlexanderPiece_le_knotMinusAlexanderFiltration a c.property⟩ :
        H.knotMinusAlexanderFiltration A a) :=
  (rfl)

/-- Every class of `F_a ⧸ F_{a - 1}` is the class of the degree-`a` component of a
representative. -/
private theorem pieceToGraded_topPart (a : ℤ) (c : H.knotMinusAlexanderFiltration A a) :
    pieceToGraded a ⟨topPart (A := A) a c, topPart_mem (H := H) a c⟩ =
      (Submodule.Quotient.mk c : H.knotMinusAlexanderGradedPiece A a) := by
  rw [pieceToGraded_apply, Submodule.Quotient.eq, Submodule.mem_comap]
  simpa only [Submodule.coe_sub, Submodule.coe_subtype, neg_sub] using
    (H.knotMinusAlexanderFiltration A (a - 1)).neg_mem (sub_topPart_mem c.property)

private theorem pieceToGraded_bijective (a : ℤ) :
    Function.Bijective (pieceToGraded (H := H) (A := A) a) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun q => ?_⟩
  · -- A chain of degree `a` lying in `F_{a - 1}` vanishes.
    rw [pieceToGraded_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hc
    refine Subtype.ext ?_
    ext x k
    by_contra hk
    have h₁ := mem_knotMinusAlexanderPiece_iff.mp c.property x k hk
    have h₂ := hc x k hk
    omega
  · induction q using Submodule.Quotient.induction_on with
    | _ c => exact ⟨_, pieceToGraded_topPart a c⟩

variable (H A) in
/-- **The associated graded of the Alexander filtration is `CFK⁻`, as modules.** The quotient
`F_a ⧸ F_{a - 1}` of the Alexander filtration of `CF⁻` is identified over `𝔽₂` with the chains of
`CFK⁻` of Alexander degree `a`: a class goes to the degree-`a` component of any representative
(`TauCeti.HeegaardRegionSystem.coeff_knotMinusAlexanderGradedEquiv_mk`), and a chain of degree `a`
to its class. -/
noncomputable def knotMinusAlexanderGradedEquiv (a : ℤ) :
    H.knotMinusAlexanderGradedPiece A a ≃ₗ[ZMod 2] H.knotMinusAlexanderPiece A a :=
  (LinearEquiv.ofBijective _ (pieceToGraded_bijective a)).symm

/-- The inverse of `TauCeti.HeegaardRegionSystem.knotMinusAlexanderGradedEquiv` sends a chain of
Alexander degree `a` to its class in `F_a ⧸ F_{a - 1}`. -/
@[simp]
theorem knotMinusAlexanderGradedEquiv_symm_apply (a : ℤ) (c : H.knotMinusAlexanderPiece A a) :
    (H.knotMinusAlexanderGradedEquiv A a).symm c = Submodule.Quotient.mk
      (⟨c, knotMinusAlexanderPiece_le_knotMinusAlexanderFiltration a c.property⟩ :
        H.knotMinusAlexanderFiltration A a) :=
  (rfl)

/-- The class of a chain of Alexander degree `a` is identified with that chain. -/
@[simp]
theorem knotMinusAlexanderGradedEquiv_mk (a : ℤ) (c : H.knotMinusAlexanderPiece A a) :
    H.knotMinusAlexanderGradedEquiv A a (Submodule.Quotient.mk
      (⟨c, knotMinusAlexanderPiece_le_knotMinusAlexanderFiltration a c.property⟩ :
        H.knotMinusAlexanderFiltration A a)) = c :=
  (H.knotMinusAlexanderGradedEquiv A a).apply_symm_apply c

/-- The identification of `F_a ⧸ F_{a - 1}` with the chains of `CFK⁻` of degree `a` keeps exactly
the terms `U ^ k x` with `A(x) - k = a` of any representative. -/
@[simp]
theorem coeff_knotMinusAlexanderGradedEquiv_mk (a : ℤ) (c : H.knotMinusAlexanderFiltration A a)
    (x : H.Generator) (k : ℕ) :
    ((H.knotMinusAlexanderGradedEquiv A a (Submodule.Quotient.mk c) :
        H.Generator →₀ (ZMod 2)[X]) x).coeff k =
      if A x - k = a then ((c : H.Generator →₀ (ZMod 2)[X]) x).coeff k else 0 := by
  rw [← pieceToGraded_topPart, knotMinusAlexanderGradedEquiv,
    LinearEquiv.ofBijective_symm_apply_apply]
  exact coeff_topPart a c x k

end AssociatedGraded

section Infinity

/-- **The Alexander filtration of `CF⁻` is the second filtration of `C{i ≤ 0} ⊆ CFK^∞`.** A chain
of the subcomplex `C{i ≤ 0}` of `CFK^∞` is supported on the cells `[x, i, j]` with `j ≤ a` exactly
when its image in `CF⁻` lies in the level `F_a` of the Alexander filtration. -/
theorem knotInfinityMinusEquiv_mem_knotMinusAlexanderFiltration_iff {a : ℤ}
    {c : H.knotInfinityMinusSubmodule A} :
    H.knotInfinityMinusEquiv A c ∈ H.knotMinusAlexanderFiltration A a ↔
      (c : H.Generator × ℤ × ℤ →₀ ZMod 2) ∈ H.knotInfinityFiltration {p | p.2 ≤ a} := by
  have hc := (c : H.knotInfinityAlexanderSubmodule A).property
  have hc0 := mem_knotInfinityMinusSubmodule_iff.mp c.property
  rw [mem_knotInfinityFiltration_iff] at hc0 ⊢
  simp only [mem_knotMinusAlexanderFiltration_iff, coeff_knotInfinityMinusEquiv_apply]
  refine ⟨fun h ⟨x, i, j⟩ hg => ?_,
    fun h x k hk => by simpa using h _ (Finsupp.mem_support_iff.mpr hk)⟩
  -- The cell `[x, i, A(x) + i]`, with `i ≤ 0`, is the term `U ^ (-i) x`.
  have hj := eq_of_mem_knotInfinityAlexanderSubmodule hc hg
  simp only [Prod.mk.injEq, true_and] at hj
  have hi : i ≤ 0 := hc0 _ hg
  have hk : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
  have := h x (-i).toNat (by
    rw [hk, neg_neg, sub_neg_eq_add, ← hj]
    exact Finsupp.mem_support_iff.mp hg)
  simp only [Set.mem_ofPred_eq]
  omega

end Infinity

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {w z : Basepoint}

section Differential

variable {x y : H.Generator}

/-- **The minus differential of the diagram pointed at `w` is filtered by the Alexander grading**:
a nonzero coefficient of `U ^ k` in its coefficient from `x` to `y` forces `A(y) - k ≤ A(x)`. -/
theorem sub_le_of_coeff_minusCoefficient_withBasepoints_ne_zero
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    {k : ℕ}
    (h : ((H.withBasepoints fun _ : Unit => H.basepoint w).minusCoefficient χ x y).coeff k ≠ 0) :
    A y - k ≤ A x := by
  obtain ⟨D, hD, hk⟩ := exists_mem_minusDomains_of_coeff_minusCoefficient_ne_zero h
  rw [minusDomains_withBasepoints] at hD
  simp only [Finset.univ_unique, Finset.sum_singleton] at hk
  have := hA (mem_minusDomains_iff.mp hD).1
  have := basepoint_nonneg_of_mem_minusDomains hD z
  omega

/-- **The level-preserving terms of the minus differential are those of `CFK⁻`.** Unless the term
`U ^ k y` lies in a lower Alexander level than `x`, the coefficient of `U ^ k` from `x` to `y` in
the minus differential of the diagram pointed at `w` is that of the minus knot differential: the
domains with `n_w = k` and `A(x) ≤ A(y) - k` have `n_z = 0`. -/
theorem coeff_minusCoefficient_withBasepoints_of_le
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    {k : ℕ} (hxy : A x ≤ A y - k) :
    ((H.withBasepoints fun _ : Unit => H.basepoint w).minusCoefficient χ x y).coeff k =
      (H.knotMinusCoefficient χ w z x y).coeff k := by
  by_cases hfin : (H.minusDomains χ x y).Finite
  · rw [coeff_minusCoefficient (by rwa [minusDomains_withBasepoints]),
      coeff_knotMinusCoefficient hfin, minusDomains_withBasepoints]
    congr 3
    ext D
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine and_congr_right fun hD => ⟨fun hk => ⟨hk, ?_⟩, And.left⟩
    have := hA (mem_minusDomains_iff.mp hD).1
    have := basepoint_nonneg_of_mem_minusDomains hD z
    omega
  · rw [minusCoefficient_eq_zero_of_infinite (by rwa [minusDomains_withBasepoints]),
      knotMinusCoefficient_eq_zero_of_infinite hfin]

/-- **The Alexander filtration is a filtration of `CF⁻`**: the minus differential of the diagram
pointed at `w` maps each level `F_a` into itself. -/
theorem minusDifferential_withBasepoints_mem_knotMinusAlexanderFiltration
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    {a : ℤ} {c : H.Generator →₀ (ZMod 2)[X]} (hc : c ∈ H.knotMinusAlexanderFiltration A a) :
    (H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ c ∈
      H.knotMinusAlexanderFiltration A a :=
  mem_knotMinusAlexanderFiltration_of_coeff (H := H)
    ((H.withBasepoints fun _ : Unit => H.basepoint w).minusCoefficient χ)
    (minusDifferential_apply (H := H.withBasepoints fun _ : Unit => H.basepoint w))
    (fun _ _ _ hj => by simpa using sub_le_of_coeff_minusCoefficient_withBasepoints_ne_zero hA hj)
    hc

/-- **The associated graded differential of the Alexander filtration is the minus knot
differential.** On a chain in `F_a`, the minus differential of the diagram pointed at `w` and the
minus knot differential differ by a chain in `F_{a - 1}`: the domains with `n_z > 0` lower the
Alexander level. -/
theorem minusDifferential_withBasepoints_sub_knotMinusDifferential_mem
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    {a : ℤ} {c : H.Generator →₀ (ZMod 2)[X]} (hc : c ∈ H.knotMinusAlexanderFiltration A a) :
    (H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ c -
        H.knotMinusDifferential χ w z c ∈ H.knotMinusAlexanderFiltration A (a - 1) := by
  refine mem_knotMinusAlexanderFiltration_of_coeff (H := H)
    (f := fun c => (H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ c -
        H.knotMinusDifferential χ w z c)
    (fun x y => (H.withBasepoints fun _ : Unit => H.basepoint w).minusCoefficient χ x y -
      H.knotMinusCoefficient χ w z x y) (fun c y => ?_) (fun x y j hj => ?_) hc
  · rw [Finsupp.sub_apply, minusDifferential_apply, knotMinusDifferential_apply,
      ← Finsupp.sum_sub]
    simp only [mul_sub]
  · -- A term that keeps the level has the same coefficient in both differentials.
    by_contra hlt
    rw [coeff_sub, coeff_minusCoefficient_withBasepoints_of_le hA (by omega), sub_self] at hj
    exact hj rfl

/-- **The minus knot differential preserves the Alexander degree of the chains of `CFK⁻`.** -/
theorem knotMinusDifferential_mem_knotMinusAlexanderPiece
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    {a : ℤ} {c : H.Generator →₀ (ZMod 2)[X]} (hc : c ∈ H.knotMinusAlexanderPiece A a) :
    H.knotMinusDifferential χ w z c ∈ H.knotMinusAlexanderPiece A a := by
  simpa using (isHomogeneous_knotMinusDifferential_knotMinusAlexanderPiece (χ := χ) hA).map_mem hc

end Differential

section GradedDifferential

variable (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
  A x - A y = D (H.basepoint z) - D (H.basepoint w))

variable (χ) in
/-- The differential induced on `F_a ⧸ F_{a - 1}` by the minus differential of the diagram pointed
at `w`, which preserves the Alexander filtration. -/
noncomputable def knotMinusAlexanderGradedDifferential (a : ℤ) :
    H.knotMinusAlexanderGradedPiece A a →ₗ[(ZMod 2)[X]] H.knotMinusAlexanderGradedPiece A a :=
  let d := ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ).restrict
    (p := H.knotMinusAlexanderFiltration A a) (q := H.knotMinusAlexanderFiltration A a)
    fun _ hc => minusDifferential_withBasepoints_mem_knotMinusAlexanderFiltration hA hc
  Submodule.mapQ _ _ d fun _ hc => minusDifferential_withBasepoints_mem_knotMinusAlexanderFiltration
    hA hc

/-- On a representative, the induced differential is the class of the minus differential of the
diagram pointed at `w`. -/
@[simp]
theorem knotMinusAlexanderGradedDifferential_mk (a : ℤ) (c : H.knotMinusAlexanderFiltration A a) :
    knotMinusAlexanderGradedDifferential χ hA a (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk
        (⟨(H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ c,
          minusDifferential_withBasepoints_mem_knotMinusAlexanderFiltration hA c.property⟩ :
          H.knotMinusAlexanderFiltration A a) :=
  (rfl)

/-- **The associated graded complex of the Alexander filtration of `CF⁻` is `CFK⁻`.** Under the
identification of `F_a ⧸ F_{a - 1}` with the chains of `CFK⁻` of Alexander degree `a`, the
differential induced by the minus differential of the diagram pointed at `w` is the minus knot
differential, which counts only the domains with `n_z = 0`. -/
theorem knotMinusAlexanderGradedEquiv_knotMinusAlexanderGradedDifferential (a : ℤ)
    (q : H.knotMinusAlexanderGradedPiece A a) :
    H.knotMinusAlexanderGradedEquiv A a (knotMinusAlexanderGradedDifferential χ hA a q) =
      ⟨H.knotMinusDifferential χ w z (H.knotMinusAlexanderGradedEquiv A a q),
        knotMinusDifferential_mem_knotMinusAlexanderPiece hA
          (H.knotMinusAlexanderGradedEquiv A a q).property⟩ := by
  obtain ⟨c, rfl⟩ := (H.knotMinusAlexanderGradedEquiv A a).symm.surjective q
  refine (H.knotMinusAlexanderGradedEquiv A a).symm.injective ?_
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
    knotMinusAlexanderGradedEquiv_symm_apply, knotMinusAlexanderGradedEquiv_symm_apply,
    knotMinusAlexanderGradedDifferential_mk, Submodule.Quotient.eq, Submodule.mem_comap]
  exact minusDifferential_withBasepoints_sub_knotMinusDifferential_mem hA
    (knotMinusAlexanderPiece_le_knotMinusAlexanderFiltration a c.property)

/-- The associated graded differential squares to zero when the minus differential of the diagram
pointed at `w` does. -/
theorem knotMinusAlexanderGradedDifferential_comp_self_eq_zero
    (hd : (H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ ∘ₗ
      (H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ = 0) (a : ℤ) :
    knotMinusAlexanderGradedDifferential χ hA a ∘ₗ knotMinusAlexanderGradedDifferential χ hA a =
      0 := by
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | _ c =>
    have h := LinearMap.congr_fun hd c
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    simp [h]

end GradedDifferential

end HeegaardRegionSystem

end TauCeti
