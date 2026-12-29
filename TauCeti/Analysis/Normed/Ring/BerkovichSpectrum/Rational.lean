/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Normalization
public import Mathlib.RingTheory.Ideal.Operations

import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Rational subspaces of the Berkovich spectrum

`TauCeti.Spectrum.rationalSubset s g` is the locus where `g` does not vanish and dominates
every element of `s`. A set is rational if it has such a presentation with finitely many
numerators generating the unit ideal together with the denominator. The unit ideal
condition rules out simultaneous vanishing, making this locus closed.

Rational subspaces are stable under finite intersections and inverse images along
bounded ring maps. The intersection formula uses the same augmented numerator sets as
`TauCeti.ValuationSpectrum.rationalSubset_inter` for adic spectra.

If some unit has the same value `c < 1` at every point, rational subspaces form a basis of closed
neighborhoods, and those that contain a given point intersect in this point. This holds over a
nontrivially normed field, and also for a ring without a base field that has a unit `u` with
`ρ u < 1` and `ρ u * ρ u⁻¹ ≤ 1` for the spectral seminorm `ρ`
(`TauCeti.Spectrum.apply_eq_smoothingFun_of_mul_inv_le_one`). The separating inequalities use
powers, so the values of the scalars can be discrete.
Over a nontrivially normed ultrametric field, rational subspaces descend along bounded maps with
dense image. In particular completion preserves and reflects rationality.

The loci of weak comparisons of an evaluation with a rational power of a unit value are
rational subspaces (`Units.isRationalSubset_setOfPred_apply_le_rpow` and
`Units.isRationalSubset_setOfPred_rpow_le_apply`). Their intersections give rational bands.

## References

* J. Anschütz, G. Bosco, A.-C. Le Bras, J. E. Rodríguez Camargo and P. Scholze,
  *Analytic de Rham stacks of Fargues–Fontaine curves*, arXiv:2510.15196v2,
  Definition 3.1.5 and Lemma 3.1.8.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, arXiv:1301.0792v5 (2015),
  Definitions 2.4.8 and 2.4.14.
-/

public section

open Set Topology Filter
open scoped Pointwise

namespace TauCeti.Spectrum

section Ring

variable {A B : Type*} [SeminormedRing A] [SeminormedRing B]

/-- The locus where the ratios with numerators in `s` and denominator `g` are defined and
have absolute value at most one. -/
def rationalSubset (s : Set A) (g : A) : Set (Spectrum A) :=
  {x | (∀ a ∈ s, x a ≤ x g) ∧ x g ≠ 0}

theorem rationalSubset_def (s : Set A) (g : A) :
    rationalSubset s g = {x : Spectrum A | (∀ a ∈ s, x a ≤ x g) ∧ x g ≠ 0} :=
  (rfl)

@[simp]
theorem mem_rationalSubset_iff {s : Set A} {g : A} {x : Spectrum A} :
    x ∈ rationalSubset s g ↔ (∀ a ∈ s, x a ≤ x g) ∧ x g ≠ 0 :=
  (Iff.rfl)

@[simp]
theorem rationalSubset_zero (s : Set A) : rationalSubset s 0 = ∅ := by
  ext
  simp

@[simp]
theorem rationalSubset_empty_one : rationalSubset (∅ : Set A) 1 = univ := by
  ext
  simp

/-- Pulling back the inequalities amounts to applying the ring map to their coefficients. -/
@[simp]
theorem preimage_comap_rationalSubset (f : A →+* B) (hf : f.IsBounded) (s : Set A) (g : A) :
    comap f hf ⁻¹' rationalSubset s g = rationalSubset (f '' s) (f g) := by
  ext
  simp

/-- For an intersection, include each denominator among its own numerators before
multiplying the presentations. This retains both sets of inequalities even if one
numerator set is empty. -/
theorem rationalSubset_inter (s t : Set A) (g h : A) :
    rationalSubset s g ∩ rationalSubset t h =
      rationalSubset (insert g s * insert h t) (g * h) := by
  ext x
  simp only [mem_inter_iff, mem_rationalSubset_iff, map_mul, mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨hs, hg⟩, ht, hh⟩
    refine ⟨?_, hg, hh⟩
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_mul.mp ha
    rw [map_mul]
    have hs' : ∀ b ∈ insert g s, x b ≤ x g := forall_mem_insert.mpr ⟨le_rfl, hs⟩
    have ht' : ∀ c ∈ insert h t, x c ≤ x h := forall_mem_insert.mpr ⟨le_rfl, ht⟩
    exact mul_le_mul (hs' b hb) (ht' c hc) (apply_nonneg x c) (apply_nonneg x g)
  · rintro ⟨hst, hg, hh⟩
    refine ⟨⟨fun a ha ↦ ?_, hg⟩, fun b hb ↦ ?_, hh⟩
    · apply (mul_le_mul_iff_left₀ ((apply_nonneg x h).lt_of_ne hh.symm)).mp
      rw [← map_mul]
      exact hst _ (mul_mem_mul (mem_insert_of_mem _ ha) (mem_insert _ _))
    · apply (mul_le_mul_iff_right₀ ((apply_nonneg x g).lt_of_ne hg.symm)).mp
      rw [← map_mul]
      exact hst _ (mul_mem_mul (mem_insert _ _) (mem_insert_of_mem _ hb))

/-- A strict inequality gives an interior point of the corresponding ratio locus. -/
theorem rationalSubset_singleton_mem_nhds {x : Spectrum A} {a g : A} (h : x a < x g) :
    rationalSubset {a} g ∈ 𝓝 x := by
  refine mem_of_superset ((isOpen_lt (continuous_eval a) (continuous_eval g)).mem_nhds h) ?_
  intro y hy
  exact mem_rationalSubset_iff.mpr
    ⟨forall_mem_singleton.mpr (le_of_lt hy), ((apply_nonneg y a).trans_lt hy).ne'⟩

end Ring

variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B]
  {s : Set A} {g : A} {U V : Set (Spectrum A)}

/-- A rational subspace admits a finite presentation generating the unit ideal. -/
def IsRationalSubset (U : Set (Spectrum A)) : Prop :=
  ∃ (s : Set A) (g : A), s.Finite ∧ Ideal.span (insert g s) = ⊤ ∧ U = rationalSubset s g

theorem isRationalSubset_iff :
    IsRationalSubset U ↔
      ∃ (s : Set A) (g : A), s.Finite ∧ Ideal.span (insert g s) = ⊤ ∧ U = rationalSubset s g :=
  (Iff.rfl)

/-- When the data generate the unit ideal the weak inequalities imply nonvanishing. -/
theorem mem_rationalSubset_iff_of_span_eq_top (h : Ideal.span (insert g s) = ⊤)
    {x : Spectrum A} : x ∈ rationalSubset s g ↔ ∀ a ∈ s, x a ≤ x g := by
  rw [mem_rationalSubset_iff, and_iff_left_iff_imp]
  intro hx hg
  have hle : Ideal.span (insert g s) ≤ x.toMulRingSeminorm.ker := by
    refine Ideal.span_le.mpr fun a ha ↦ ?_
    rw [SetLike.mem_coe, MulRingSeminorm.mem_ker, coe_toMulRingSeminorm]
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact hg
    · exact le_antisymm ((hx a ha).trans_eq hg) (apply_nonneg x a)
  rw [h] at hle
  exact x.toMulRingSeminorm.isPrime_ker.ne_top (top_unique hle)

/-- If `g` and the elements of `s` generate the unit ideal, `rationalSubset s g` is closed
even when `s` is infinite. -/
theorem isClosed_rationalSubset (h : Ideal.span (insert g s) = ⊤) :
    IsClosed (rationalSubset s g) := by
  have heq : rationalSubset s g = ⋂ a ∈ s, {x : Spectrum A | x a ≤ x g} := by
    ext
    simp only [mem_rationalSubset_iff_of_span_eq_top h, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun a _ ↦ isClosed_le (continuous_eval a) (continuous_eval g)

/-- Rational subspaces are closed in the topology of pointwise convergence. -/
theorem IsRationalSubset.isClosed (hU : IsRationalSubset U) : IsClosed U := by
  obtain ⟨s, g, -, h, rfl⟩ := hU
  exact isClosed_rationalSubset h

@[simp]
theorem isRationalSubset_univ : IsRationalSubset (univ : Set (Spectrum A)) :=
  ⟨∅, 1, finite_empty, by simp, rationalSubset_empty_one.symm⟩

@[simp]
theorem isRationalSubset_empty : IsRationalSubset (∅ : Set (Spectrum A)) :=
  ⟨{1}, 0, finite_singleton _, by simp, (rationalSubset_zero _).symm⟩

/-- Intersections of two rational subspaces are rational. -/
theorem IsRationalSubset.inter (hU : IsRationalSubset U) (hV : IsRationalSubset V) :
    IsRationalSubset (U ∩ V) := by
  obtain ⟨s, g, hs, hg, rfl⟩ := hU
  obtain ⟨t, h, ht, hh, rfl⟩ := hV
  refine ⟨_, _, (hs.insert g).mul (ht.insert h), ?_, rationalSubset_inter s t g h⟩
  rw [insert_eq_of_mem (mul_mem_mul (mem_insert g s) (mem_insert h t)),
    ← Ideal.span_mul_span, hg, hh, Ideal.top_mul]

/-- Rational subspaces pull back to rational subspaces under bounded ring maps. -/
theorem IsRationalSubset.preimage_comap (hU : IsRationalSubset U) (f : A →+* B)
    (hf : f.IsBounded) : IsRationalSubset (comap f hf ⁻¹' U) := by
  obtain ⟨s, g, hs, hg, rfl⟩ := hU
  refine ⟨_, _, hs.image f, ?_, preimage_comap_rationalSubset f hf s g⟩
  rw [← image_insert_eq, ← Ideal.map_span, hg, Ideal.map_top]

/-- A unit among the entries of a finite presentation ensures rationality. -/
theorem isRationalSubset_of_isUnit_mem (hs : s.Finite) {a : A} (ha : a ∈ insert g s)
    (hu : IsUnit a) : IsRationalSubset (rationalSubset s g) :=
  ⟨s, g, hs, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ha) hu, rfl⟩

/-! ### Rational neighborhoods

Some unit `u` is assumed to have the same value `c < 1` at every point. It replaces the scalars of
a base field. The value has to be constant. For example, give `F[T, T⁻¹]` over a field `F` the
largest of the norms with `‖∑ aₙ Tⁿ‖ = max {rⁿ | aₙ ≠ 0}` for `r` in `[1/4, 1/2]`. Then `T` is a
unit with values in `[1/4, 1/2]`, and the points given by these `r` lie in the same rational
subspaces. -/

section Unit

variable {u : A} {c : ℝ}

/-- Two distinct points at which a unit has the same value `c < 1` can be separated by a rational
neighborhood. -/
theorem exists_isRationalSubset_mem_nhds_notMem_of_isUnit (hu : IsUnit u) (hc : c < 1)
    {x y : Spectrum A} (hx : x u = c) (hy : y u = c) (hne : x ≠ y) :
    ∃ U : Set (Spectrum A), IsRationalSubset U ∧ U ∈ 𝓝 x ∧ y ∉ U := by
  obtain ⟨a, ha⟩ := not_forall.mp (mt ext hne)
  rcases lt_or_gt_of_ne ha with hlt | hlt
  · obtain ⟨b, v, hv, hxb, hyb⟩ :=
      TauCeti.exists_isUnit_apply_lt_apply_lt hu hc hx hy hlt
    refine ⟨rationalSubset {b} v, isRationalSubset_of_isUnit_mem (finite_singleton _)
      (mem_insert _ _) hv, rationalSubset_singleton_mem_nhds hxb, ?_⟩
    exact fun hmem ↦ hyb.not_ge ((mem_rationalSubset_iff.mp hmem).1 b rfl)
  · obtain ⟨b, v, hv, hyb, hxb⟩ :=
      TauCeti.exists_isUnit_apply_lt_apply_lt hu hc hy hx hlt
    refine ⟨rationalSubset {v} b, isRationalSubset_of_isUnit_mem (finite_singleton _)
      (by simp) hv, rationalSubset_singleton_mem_nhds hxb, ?_⟩
    exact fun hmem ↦ hyb.not_ge ((mem_rationalSubset_iff.mp hmem).1 v rfl)

/-- If a unit has the same value `c < 1` at every point, the rational subspaces containing a point
cut out precisely that point. -/
theorem sInter_isRationalSubset_eq_singleton_of_isUnit (hu : IsUnit u) (hc : c < 1)
    (h : ∀ x : Spectrum A, x u = c) (x : Spectrum A) :
    ⋂₀ {U : Set (Spectrum A) | IsRationalSubset U ∧ x ∈ U} = {x} := by
  refine subset_antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr fun _ hU ↦ hU.2)
  by_contra hne
  obtain ⟨U, hU, hx, hny⟩ :=
    exists_isRationalSubset_mem_nhds_notMem_of_isUnit hu hc (h x) (h y) (Ne.symm hne)
  exact hny (mem_sInter.mp hy U ⟨hU, mem_of_mem_nhds hx⟩)

/-- If a unit has the same value `c < 1` at every point, the rational subspaces that are
neighborhoods of `x` form a basis at `x`. Compare the rational subspaces that encircle a point in
Kedlaya–Liu, *Relative p-adic Hodge theory: Foundations*, Definition 2.4.8. -/
theorem nhds_basis_isRationalSubset_of_isUnit (hu : IsUnit u) (hc : c < 1)
    (h : ∀ x : Spectrum A, x u = c) (x : Spectrum A) :
    (𝓝 x).HasBasis (fun U : Set (Spectrum A) ↦ IsRationalSubset U ∧ U ∈ 𝓝 x) id := by
  simp only [and_comm (a := IsRationalSubset _)]
  refine hasBasis_self.mpr fun W hW ↦ ?_
  let I := {U : Set (Spectrum A) // IsRationalSubset U ∧ U ∈ 𝓝 x}
  have : Nonempty I := ⟨⟨univ, isRationalSubset_univ, univ_mem⟩⟩
  have hd : Directed (· ⊇ ·) (fun i : I ↦ i.val) := fun i j ↦
    ⟨⟨i.val ∩ j.val, i.property.1.inter j.property.1, inter_mem i.property.2 j.property.2⟩,
      inter_subset_left, inter_subset_right⟩
  have hnhds : ∀ y ∈ ⋂ i : I, i.val, W ∈ 𝓝 y := by
    intro y hy
    by_contra hyW
    have hne : x ≠ y := fun he ↦ hyW (he ▸ hW)
    obtain ⟨U, hU, hx, hny⟩ :=
      exists_isRationalSubset_mem_nhds_notMem_of_isUnit hu hc (h x) (h y) hne
    exact hny (mem_iInter.mp hy ⟨U, hU, hx⟩)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace hd
    (fun i : I ↦ i.property.1.isClosed) (mem_nhdsSet_iff_forall.mpr hnhds)
  exact ⟨i.val, i.property.2, i.property.1, hi⟩

/-- If a unit has the same value `c < 1` at every point, a compact set covered by open sets `W i`
is covered by the interiors of finitely many rational subspaces, each contained in some `W i`.
Compare the covers by interiors in Kedlaya–Liu, *Relative p-adic Hodge theory: Foundations*,
Definition 2.4.14. -/
theorem exists_finite_isRationalSubset_refinement_of_isCompact (hu : IsUnit u) (hc : c < 1)
    (h : ∀ x : Spectrum A, x u = c) {ι : Type*} {W : ι → Set (Spectrum A)}
    (ho : ∀ i, IsOpen (W i)) {K : Set (Spectrum A)} (hK : IsCompact K) (hKW : K ⊆ ⋃ i, W i) :
    ∃ S : Finset (Set (Spectrum A)), (∀ U ∈ S, IsRationalSubset U ∧ ∃ i, U ⊆ W i) ∧
      K ⊆ ⋃ U ∈ S, interior U := by
  have hex (x) (hx : x ∈ K) : ∃ U, (IsRationalSubset U ∧ U ∈ 𝓝 x) ∧ ∃ i, U ⊆ W i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hKW hx)
    obtain ⟨U, hU, hsub⟩ :=
      (nhds_basis_isRationalSubset_of_isUnit hu hc h x).mem_iff.mp ((ho i).mem_nhds hi)
    exact ⟨U, hU, i, hsub⟩
  choose! U hU hsub using hex
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x ↦ interior (U x))
    fun x hx ↦ interior_mem_nhds.mpr (hU x hx).2
  classical
  refine ⟨t.image U, ?_, by simpa using ht⟩
  simp only [Finset.forall_mem_image]
  exact fun x hx ↦ ⟨(hU x (htK x hx)).1, hsub x (htK x hx)⟩

end Unit

/-- Clearing the denominator of a rational power of a unit value gives an integer power. -/
private theorem unit_rpow_comparison (x : Spectrum A) (z : Aˣ) (m : ℤ)
    {n : ℕ} (hn : n ≠ 0) :
    0 < x z ^ ((m : ℝ) / n) ∧ x ↑(z ^ m) = (x z ^ ((m : ℝ) / n)) ^ n := by
  have hc : 0 < x z := (apply_nonneg x _).lt_of_ne (z.isUnit.map x).ne_zero.symm
  have hp := Real.rpow_pos_of_pos hc ((m : ℝ) / n)
  have he : x ↑(z ^ m) = (x z ^ ((m : ℝ) / n)) ^ n := by
    rw [map_units_zpow, ← Real.rpow_mul_natCast hc.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Real.rpow_intCast]
  exact ⟨hp, he⟩

/-- The upper bound by a rational power of a unit value defines a rational subspace. -/
theorem _root_.Units.isRationalSubset_setOfPred_apply_le_rpow (z : Aˣ) (a : A) (m : ℤ)
    {n : ℕ} (hn : n ≠ 0) :
    IsRationalSubset {x : Spectrum A | x a ≤ x z ^ ((m : ℝ) / n)} := by
  have h : IsRationalSubset (rationalSubset {a ^ n} ↑(z ^ m)) :=
    isRationalSubset_of_isUnit_mem (finite_singleton _) (mem_insert _ _) (z ^ m).isUnit
  convert h using 1
  ext x
  obtain ⟨hp, he⟩ := unit_rpow_comparison x z m hn
  rw [mem_rationalSubset_iff, forall_mem_singleton, map_pow, he,
    and_iff_left (pow_ne_zero n hp.ne'), pow_le_pow_iff_left₀ (apply_nonneg x a) hp.le hn,
    mem_ofPred_eq]

/-- The lower bound by a rational power of a unit value defines a rational subspace. -/
theorem _root_.Units.isRationalSubset_setOfPred_rpow_le_apply (z : Aˣ) (a : A) (m : ℤ)
    {n : ℕ} (hn : n ≠ 0) :
    IsRationalSubset {x : Spectrum A | x z ^ ((m : ℝ) / n) ≤ x a} := by
  have h : IsRationalSubset (rationalSubset {↑(z ^ m)} (a ^ n)) :=
    isRationalSubset_of_isUnit_mem (finite_singleton (↑(z ^ m) : A))
      (mem_insert_of_mem _ (mem_singleton _)) (z ^ m).isUnit
  convert h using 1
  ext x
  obtain ⟨hp, he⟩ := unit_rpow_comparison x z m hn
  rw [mem_rationalSubset_iff, forall_mem_singleton, map_pow, he,
    pow_le_pow_iff_left₀ hp.le (apply_nonneg x a) hn, mem_ofPred_eq]
  exact (and_iff_left_iff_imp.mpr fun hx ↦ pow_ne_zero n (hp.trans_le hx).ne').symm

variable (k : Type*) [NontriviallyNormedField k] [Algebra k A] [IsBoundedSMul k A]

include k in
/-- Distinct points can be separated by a rational neighborhood even when the value
group of `k` is discrete. -/
theorem exists_isRationalSubset_mem_nhds_notMem {x y : Spectrum A} (hne : x ≠ y) :
    ∃ U : Set (Spectrum A), IsRationalSubset U ∧ U ∈ 𝓝 x ∧ y ∉ U := by
  obtain ⟨u, hu, c, hc, h⟩ := exists_isUnit_forall_apply_eq A (algebraMap k A) isBounded_algebraMap
  exact exists_isRationalSubset_mem_nhds_notMem_of_isUnit hu hc (h x) (h y) hne

include k in
/-- The rational subspaces containing a point cut out precisely that point. -/
theorem sInter_isRationalSubset_eq_singleton (x : Spectrum A) :
    ⋂₀ {U : Set (Spectrum A) | IsRationalSubset U ∧ x ∈ U} = {x} := by
  obtain ⟨u, hu, c, hc, h⟩ := exists_isUnit_forall_apply_eq A (algebraMap k A) isBounded_algebraMap
  exact sInter_isRationalSubset_eq_singleton_of_isUnit hu hc h x

include k in
/-- The rational subspaces that are neighborhoods of `x` form a basis at `x`.
A rational subspace can also contain `x` on its boundary. -/
theorem nhds_basis_isRationalSubset (x : Spectrum A) :
    (𝓝 x).HasBasis (fun U : Set (Spectrum A) ↦ IsRationalSubset U ∧ U ∈ 𝓝 x) id := by
  obtain ⟨u, hu, c, hc, h⟩ := exists_isUnit_forall_apply_eq A (algebraMap k A) isBounded_algebraMap
  exact nhds_basis_isRationalSubset_of_isUnit hu hc h x

include k in
/-- Every open cover has a finite rational refinement whose interiors still cover. -/
theorem exists_finite_isRationalSubset_refinement {ι : Type*} (W : ι → Set (Spectrum A))
    (ho : ∀ i, IsOpen (W i)) (hc : ⋃ i, W i = univ) :
    ∃ S : Finset (Set (Spectrum A)), (∀ U ∈ S, IsRationalSubset U ∧ ∃ i, U ⊆ W i) ∧
      ⋃ U ∈ S, interior U = univ := by
  obtain ⟨u, hu, c, hc₁, h⟩ := exists_isUnit_forall_apply_eq A (algebraMap k A) isBounded_algebraMap
  obtain ⟨S, hS, hcov⟩ :=
    exists_finite_isRationalSubset_refinement_of_isCompact hu hc₁ h ho isCompact_univ hc.ge
  exact ⟨S, hS, eq_univ_of_univ_subset hcov⟩

/-! ### Descent of rational subspaces -/

/-- On a rational subspace the denominator is uniformly bounded away from zero. -/
theorem exists_pos_le_apply_of_span_eq_top (h : Ideal.span (insert g s) = ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ rationalSubset s g, ε ≤ x g := by
  rcases (rationalSubset s g).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x, hx, hmin⟩ := (isClosed_rationalSubset h).isCompact.exists_isMinOn hne
    (continuous_eval g).continuousOn
  exact ⟨x g, (apply_nonneg x g).lt_of_ne (mem_rationalSubset_iff.mp hx).2.symm,
    fun _ hy ↦ hmin hy⟩

/-- At a nonarchimedean point, perturbing each numerator and the denominator by less
than `ε` preserves the conjunction of the ratio conditions and the lower bound `ε` on
the value of the denominator. -/
private theorem mem_rationalSubset_image_and_le_iff_of_dist_lt {R : Type*} [SeminormedRing R]
    {x : Spectrum R} (hx : IsNonarchimedean x) {s : Set R} {g : R} {p : R → R} {ε : ℝ}
    (hp : ∀ a ∈ insert g s, dist a (p a) < ε) :
    (x ∈ rationalSubset (p '' s) (p g) ∧ ε ≤ x (p g)) ↔
      x ∈ rationalSubset s g ∧ ε ≤ x g := by
  have hval (a) (ha : a ∈ insert g s) :
      x a = x (p a) ∨ (x a < ε ∧ x (p a) < ε) := by
    have h := (x.apply_le_norm (a - p a)).trans_lt (by
      rw [← dist_eq_norm]
      exact hp a ha)
    by_cases hpa : ε ≤ x (p a)
    · left
      simpa using hx.add_eq_right_of_lt (map_neg_eq_map x) (h.trans_le hpa)
    · have hpa' := lt_of_not_ge hpa
      have hlt := (hx (a - p a) (p a)).trans_lt (max_lt h hpa')
      exact Or.inr ⟨by simpa using hlt, hpa'⟩
  simp only [mem_rationalSubset_iff, forall_mem_image]
  rcases hval g (mem_insert _ _) with hg | ⟨hg, hg'⟩
  · rw [← hg]
    have hs (h : ε ≤ x g) (a) (ha : a ∈ s) : x (p a) ≤ x g ↔ x a ≤ x g := by
      rcases hval a (mem_insert_of_mem _ ha) with he | ⟨hl, hr⟩
      · rw [he]
      · exact iff_of_true (hr.le.trans h) (hl.le.trans h)
    exact and_congr_left fun h ↦ and_congr_left fun _ ↦
      forall_congr' fun a ↦ forall_congr' (hs h a)
  · simp [hg.not_ge, hg'.not_ge]

variable [IsUltrametricDist k]

include k in
/-- Every rational subspace over the target of a bounded map with dense range is pulled
back from the source. The source is an algebra over a nontrivially valued ultrametric
field. No scalar action on the target needs to be chosen. -/
theorem isRationalSubset_iff_of_denseRange (f : A →+* B) (hf : f.IsBounded)
    (hd : DenseRange f) {V : Set (Spectrum B)} :
    IsRationalSubset V ↔ ∃ U, IsRationalSubset U ∧ V = comap f hf ⁻¹' U := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, g, hs, hg, rfl⟩
    obtain ⟨ε, hε, hmin⟩ := exists_pos_le_apply_of_span_eq_top hg
    obtain ⟨c, hc, hcε⟩ := NormedField.exists_norm_lt k hε
    choose p hp using fun b ↦ Metric.denseRange_iff.mp hd b ‖c‖ hc
    -- Adjoin the small scalar as a numerator. It is a unit, and prevents new points
    -- from entering the locus where the approximated denominator becomes small.
    let u := algebraMap k A c
    have hu : IsUnit u := (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hc)).map _
    refine ⟨rationalSubset (insert u (p '' s)) (p g), isRationalSubset_of_isUnit_mem
      ((hs.image p).insert u) (by simp) hu, ?_⟩
    ext x
    have hu' : x (f u) = ‖c‖ := by simpa only [comap_apply] using (comap f hf x).apply_algebraMap c
    have hiff := mem_rationalSubset_image_and_le_iff_of_dist_lt (s := s) (g := g)
      (p := f ∘ p) (isNonarchimedean_of_denseRange k f hf hd x) (fun a _ ↦ hp a)
    rw [preimage_comap_rationalSubset, image_insert_eq, image_image]
    -- On the original locus ‖c‖ < ε ≤ x g. After perturbation, the numerator u
    -- imposes exactly the transported lower bound ‖c‖ ≤ x (f (p g)).
    calc
      x ∈ rationalSubset s g ↔ x ∈ rationalSubset s g ∧ ‖c‖ ≤ x g :=
        (and_iff_left_of_imp fun h ↦ hcε.le.trans (hmin x h)).symm
      _ ↔ x ∈ rationalSubset ((f ∘ p) '' s) (f (p g)) ∧ ‖c‖ ≤ x (f (p g)) := hiff.symm
      _ ↔ x ∈ rationalSubset (insert (f u) ((f ∘ p) '' s)) (f (p g)) := by
        rw [mem_rationalSubset_iff, mem_rationalSubset_iff, forall_mem_insert, hu']
        exact and_comm.trans and_assoc.symm
  · rintro ⟨U, hU, rfl⟩
    exact hU.preimage_comap f hf

open UniformSpace

include k in
/-- The completion homeomorphism identifies rational subspaces in both directions. -/
theorem isRationalSubset_preimage_completionHomeomorph_iff :
    IsRationalSubset ((completionHomeomorph (A := A)) ⁻¹' U) ↔ IsRationalSubset U := by
  have he : ⇑(completionHomeomorph : Spectrum (Completion A) ≃ₜ Spectrum A) =
      ⇑(comap Completion.coeRingHom Completion.isBounded_coeRingHom) :=
    funext fun _ ↦ ext fun _ ↦ by simp
  rw [isRationalSubset_iff_of_denseRange k Completion.coeRingHom
    Completion.isBounded_coeRingHom Completion.denseRange_coe, ← he]
  simp [completionHomeomorph.surjective.preimage_injective.eq_iff]

end TauCeti.Spectrum
