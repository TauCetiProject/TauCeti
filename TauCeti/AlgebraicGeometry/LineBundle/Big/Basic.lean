/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.Components

/-!
# Big line-bundle classes

A line-bundle class `a` on a scheme `X` is *big* if some positive power is the product `aⁿ = c * m`
of an ample class `c` and a class `m` with a global section whose nonvanishing locus is dense
(`LineBundleClass.IsBig`). On an integral scheme the condition on the section is that it is nonzero
(`LineBundleClass.isBig_iff_exists_ne_zero`), so that on a projective variety this is Kodaira's
characterization of the line bundles of maximal Iitaka dimension: a positive multiple is the sum of
an ample and an effective divisor.

On an irreducible scheme the ample class does not matter: if `c` is ample, then `a` is big exactly
when, for some `n > 0`, the class `aⁿ * c⁻¹` has a section that is not zero at the generic point
(`LineBundleClass.IsAmple.isBig_iff`). The section can moreover be chosen to vanish outside any
given nonempty open set (`LineBundleClass.IsBig.exists_nonvanishingLocus_le`), at the cost of
enlarging `n`.

Bigness only depends on the positive powers of a class, ample classes are big, and big classes are
stable under products with big classes and with semiample classes. On an integral proper curve over
a field a class is big exactly when its degree is positive
(`LineBundleClass.isBig_iff_eulerDegree_pos`). In particular the trivial class of such a curve is
semiample but not big.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsBig`: big line-bundle classes.
* `LineBundleClass.IsAmple.isBig`, `LineBundleClass.IsBig.mul`,
  `LineBundleClass.IsBig.mul_of_isSemiample`, `LineBundleClass.isBig_pow_iff`: closure properties.
* `LineBundleClass.IsAmple.isBig_iff`: bigness tested with a fixed ample class.
* `LineBundleClass.isBig_iff_eulerDegree_pos`: bigness on curves.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Section 2.2.A, in particular Proposition 2.2.6 (Kodaira's lemma) and Corollary 2.2.7.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y : Scheme.{u}} {a b : LineBundleClass X}

/-- A line-bundle class `a` is **big** if a positive power `aⁿ` is the product of an ample class
and the class of a line bundle with a global section whose nonvanishing locus is dense. On an
integral scheme this means that the section is nonzero. -/
def IsBig (a : LineBundleClass X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : LineBundleClass X, c.IsAmple ∧ ∃ (M : InvertibleSheaf X)
    (_ : a ^ n = c * mk M) (s : Γ(M.obj, ⊤)), Dense (M.obj.nonvanishingLocus s : Set X)

/-- Bigness unfolded. -/
theorem isBig_iff : a.IsBig ↔ ∃ n : ℕ, 0 < n ∧ ∃ c : LineBundleClass X, c.IsAmple ∧
    ∃ (M : InvertibleSheaf X) (_ : a ^ n = c * mk M) (s : Γ(M.obj, ⊤)),
      Dense (M.obj.nonvanishingLocus s : Set X) :=
  Iff.rfl

/-- On an integral scheme a class is big exactly when a positive power of it is the product of an
ample class and the class of a line bundle with a nonzero global section. -/
theorem isBig_iff_exists_ne_zero [IsIntegral X] :
    a.IsBig ↔ ∃ n : ℕ, 0 < n ∧ ∃ c : LineBundleClass X, c.IsAmple ∧
      ∃ (M : InvertibleSheaf X) (_ : a ^ n = c * mk M) (s : Γ(M.obj, ⊤)), s ≠ 0 := by
  have (M : InvertibleSheaf X) (s : Γ(M.obj, ⊤)) :
      Dense (M.obj.nonvanishingLocus s : Set X) ↔ s ≠ 0 := by
    rw [ne_eq, ← Modules.nonvanishingLocus_eq_bot_iff, ← ne_eq,
      TopologicalSpace.Opens.ne_bot_iff_nonempty]
    exact ⟨fun h ↦ h.nonempty, fun h ↦ (M.obj.nonvanishingLocus s).isOpen.dense h⟩
  simp only [isBig_iff, this]

/-- An ample class is big. -/
theorem IsAmple.isBig (h : a.IsAmple) : a.IsBig := by
  obtain ⟨M, hM⟩ := mk_surjective (1 : LineBundleClass X)
  obtain ⟨s, hs⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top M).mp hM
  exact ⟨1, one_pos, a, h, M, by rw [pow_one, hM, mul_one], s,
    by rw [hs]; exact dense_univ⟩

/-- If a positive power of `a` is big, then so is `a`. -/
theorem IsBig.of_pow {n : ℕ} (hn : 0 < n) (h : (a ^ n).IsBig) : a.IsBig := by
  obtain ⟨m, hm, c, hc, M, hM, s, hs⟩ := h
  exact ⟨n * m, Nat.mul_pos hn hm, c, hc, M, by rwa [pow_mul], s, hs⟩

/-- Sections of `M` and `N` with dense nonvanishing loci give such a section of a line bundle
representing `M ^ m * N ^ n`, for `m, n > 0`, vanishing at the points where one of them does. -/
private theorem exists_dense_nonvanishingLocus {M N : InvertibleSheaf X} {s : Γ(M.obj, ⊤)}
    {t : Γ(N.obj, ⊤)} (hs : Dense (M.obj.nonvanishingLocus s : Set X))
    (ht : Dense (N.obj.nonvanishingLocus t : Set X)) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ (K : InvertibleSheaf X) (_ : mk K = mk M ^ m * mk N ^ n) (u : Γ(K.obj, ⊤)),
      Dense (K.obj.nonvanishingLocus u : Set X) ∧
        K.obj.nonvanishingLocus u ≤ M.obj.nonvanishingLocus s := by
  obtain ⟨M', hM'⟩ := mk_surjective (mk M ^ m)
  obtain ⟨s', hs'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hm hM' s
  obtain ⟨N', hN'⟩ := mk_surjective (mk N ^ n)
  obtain ⟨t', ht'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hn hN' t
  have hu : (M' ⊗ N').obj.nonvanishingLocus (Modules.tmulRight M'.obj t' s') =
      M.obj.nonvanishingLocus s ⊓ N.obj.nonvanishingLocus t :=
    (Modules.nonvanishingLocus_tmulRight s' t').trans (by rw [hs', ht'])
  refine ⟨M' ⊗ N', by rw [mk_tensorObj, hM', hN'], _, ?_, hu.trans_le inf_le_left⟩
  rw [hu, TopologicalSpace.Opens.coe_inf]
  exact hs.inter_of_isOpen_left ht (M.obj.nonvanishingLocus s).isOpen

/-- The product of two big classes is big. -/
theorem IsBig.mul (ha : a.IsBig) (hb : b.IsBig) : (a * b).IsBig := by
  obtain ⟨m, hm, c, hc, M, hM, s, hs⟩ := ha
  obtain ⟨n, hn, d, hd, N, hN, t, ht⟩ := hb
  obtain ⟨K, hK, u, hu, -⟩ := exists_dense_nonvanishingLocus hs ht hn hm
  refine ⟨m * n, Nat.mul_pos hm hn, c ^ n * d ^ m, (hc.pow hn).mul (hd.pow hm), K, ?_, u, hu⟩
  rw [mul_pow, pow_mul, hM, mul_comm m n, pow_mul, hN, hK, mul_pow, mul_pow, mul_mul_mul_comm]

/-- Every positive power of a big class is big. -/
theorem IsBig.pow (h : a.IsBig) {n : ℕ} (hn : 0 < n) : (a ^ n).IsBig := by
  induction n, hn using Nat.le_induction with
  | base => rwa [Nat.succ_eq_add_one, zero_add, pow_one]
  | succ n _ ih => exact pow_succ a n ▸ ih.mul h

/-- A positive power `aⁿ` is big exactly when `a` is. -/
@[simp]
theorem isBig_pow_iff {n : ℕ} (hn : 0 < n) : (a ^ n).IsBig ↔ a.IsBig :=
  ⟨.of_pow hn, fun h ↦ h.pow hn⟩

/-- The product of a big class and a semiample class is big. -/
theorem IsBig.mul_of_isSemiample (ha : a.IsBig) (hb : b.IsSemiample) : (a * b).IsBig := by
  obtain ⟨n, hn, c, hc, M, hM, s, hs⟩ := ha
  exact ⟨n, hn, c * b ^ n, hc.mul_of_isSemiample (hb.pow n), M,
    by rw [mul_pow, hM, mul_right_comm], s, hs⟩

/-- The product of a big class and the class of a line bundle with a section whose nonvanishing
locus is dense is big. -/
theorem IsBig.mul_mk (ha : a.IsBig) {N : InvertibleSheaf X} {t : Γ(N.obj, ⊤)}
    (ht : Dense (N.obj.nonvanishingLocus t : Set X)) : (a * mk N).IsBig := by
  obtain ⟨n, hn, c, hc, M, hM, s, hs⟩ := ha
  obtain ⟨K, hK, u, hu, -⟩ := exists_dense_nonvanishingLocus hs ht one_pos hn
  exact ⟨n, hn, c, hc, K, by rw [mul_pow, hM, hK, pow_one, mul_assoc], u, hu⟩

/-- Along an isomorphism of schemes, the pullback of a class is big exactly when the class is. -/
@[simp]
theorem isBig_pullback_iff_of_isIso (f : Y ⟶ X) [IsIso f] :
    (pullback f a).IsBig ↔ a.IsBig := by
  have key {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIso f] {a : LineBundleClass X} (h : a.IsBig) :
      (pullback f a).IsBig := by
    obtain ⟨n, hn, c, hc, M, hM, s, hs⟩ := h
    refine ⟨n, hn, pullback f c, hc.pullback f, (InvertibleSheaf.pullback f).obj M,
      by rw [← pullback_pow, hM, pullback_mul, pullback_mk], f.pullbackSections M.obj ⊤ s, ?_⟩
    exact Scheme.Hom.nonvanishingLocus_pullbackSections f s ▸ hs.preimage f.homeomorph.isOpenMap
  refine ⟨fun h ↦ ?_, key f⟩
  simpa only [pullback_comp, IsIso.inv_hom_id, pullback_id] using key (inv f) h

/-- **Kodaira's lemma.** Let `a` be a big class on an irreducible scheme and `c` an ample class.
Then some positive power `aⁿ` is the product of `c` and the class of a line bundle with a section
whose nonvanishing locus is dense and contained in a given nonempty open set `U`. -/
theorem IsBig.exists_nonvanishingLocus_le [IrreducibleSpace X] (ha : a.IsBig)
    {c : LineBundleClass X} (hc : c.IsAmple) {U : X.Opens} (hU : (U : Set X).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ ∃ (M : InvertibleSheaf X) (_ : a ^ n = c * mk M) (s : Γ(M.obj, ⊤)),
      Dense (M.obj.nonvanishingLocus s : Set X) ∧ M.obj.nonvanishingLocus s ≤ U := by
  have dense (V : X.Opens) (hV : genericPoint X ∈ V) : Dense (V : Set X) := V.isOpen.dense ⟨_, hV⟩
  obtain ⟨n, hn, d, hd, M, hM, s, hs⟩ := ha
  -- A power of `c` has a section vanishing outside `U`, and one of `d` is `c` times an effective
  -- class.
  obtain ⟨k, hk, L, hL, t, ht, htU, -⟩ := hc.exists_isAffineOpen_nonvanishingLocus_le
    ((genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr (by simpa using hU))
  obtain ⟨m, hm, hm₀⟩ :=
    ((hd.eventually_isGloballyGenerated_mul_pow c⁻¹).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨N, hN, hgen⟩ := isGloballyGenerated_iff.mp hm
  obtain ⟨r, hr⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen (genericPoint X)
  obtain ⟨K, hK, u, hu, -⟩ := exists_dense_nonvanishingLocus (dense _ hr) hs k.succ_pos
    (Nat.mul_pos hm₀ k.succ_pos)
  obtain ⟨K', hK', u', hu', hle⟩ := exists_dense_nonvanishingLocus (dense _ ht) hu one_pos one_pos
  refine ⟨n * (m * (k + 1)), by positivity, K', ?_, u', hu', hle.trans htU⟩
  rw [hK', hK, hN, hL, pow_mul, hM, mul_pow, pow_mul d, pow_one, pow_one, mul_pow, inv_pow,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_succ', mul_inv_cancel, one_mul]

/-- **Bigness does not depend on the ample class.** If `c` is an ample class on an irreducible
scheme, then `a` is big exactly when some positive power `aⁿ` is the product of `c` and the class of
a line bundle with a section whose nonvanishing locus is dense. -/
theorem IsAmple.isBig_iff [IrreducibleSpace X] {c : LineBundleClass X} (hc : c.IsAmple) :
    a.IsBig ↔ ∃ n : ℕ, 0 < n ∧ ∃ (M : InvertibleSheaf X) (_ : a ^ n = c * LineBundleClass.mk M)
      (s : Γ(M.obj, ⊤)), Dense (M.obj.nonvanishingLocus s : Set X) := by
  refine ⟨fun ha ↦ ?_, fun ⟨n, hn, M, hM, s, hs⟩ ↦ ⟨n, hn, c, hc, M, hM, s, hs⟩⟩
  obtain ⟨n, hn, M, hM, s, hs, -⟩ := ha.exists_nonvanishingLocus_le hc (U := ⊤) Set.univ_nonempty
  exact ⟨n, hn, M, hM, s, hs⟩

/-! ### Curves -/

section Curve

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))] [Nontrivial X]

/-- A big class on an integral proper curve has positive degree. -/
theorem IsBig.eulerDegree_pos (ha : a.IsBig) : 0 < eulerDegree k a := by
  obtain ⟨n, -, c, hc, M, hM, s, hs⟩ := isBig_iff_exists_ne_zero.mp ha
  have h := congrArg (eulerDegree k) hM
  rw [eulerDegree_pow_of_isIntegral, eulerDegree_mul_of_isIntegral, eulerDegree_mk] at h
  have hM₀ := M.eulerDegree_nonneg_of_ne_zero k s hs
  have hc₀ := hc.eulerDegree_pos k
  exact pos_of_mul_pos_right (h ▸ by omega : 0 < (n : ℤ) * eulerDegree k a) (Int.natCast_nonneg n)

/-- **Bigness on curves.** On an integral proper curve over a field, possibly singular, a class is
big exactly when its degree is positive. -/
theorem isBig_iff_eulerDegree_pos : a.IsBig ↔ 0 < eulerDegree k a := by
  have hX : topologicalKrullDim X ≤ 1 :=
    (relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance
  refine ⟨fun h ↦ h.eulerDegree_pos k, fun h ↦ IsAmple.isBig ?_⟩
  refine (isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one (k := k) a hX).mpr
    fun C _ _ i _ hi hC ↦ ?_
  rwa [intersectionNumber_eq_eulerDegree_of_isClosedImmersion k i hX hi hC]

end Curve

end TauCeti.AlgebraicGeometry.LineBundleClass
