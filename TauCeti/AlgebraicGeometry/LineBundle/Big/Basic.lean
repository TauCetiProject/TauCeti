/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.Components
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs

/-!
# Big line-bundle classes

A line-bundle class `a` on a scheme `X` is *big* if some positive power `aⁿ` has a section whose
nonvanishing locus is dense and affine (`LineBundleClass.IsBig`). So a big class satisfies the
condition defining ample classes at the generic points only. On an integral scheme the section has
to be nonzero, with affine nonvanishing locus (`LineBundleClass.isBig_iff_exists_ne_zero`).

On an integral scheme `X` of dimension `d`, proper over a field, these are the line bundles `L` of
maximal Iitaka dimension, that is, those for which `h⁰(X, Lⁿ)` grows like `n ^ d`. No ample class on
`X` is needed for this. If `X_s` is affine and nonempty for a section `s` of a power of `L`, then
`d` algebraically independent functions on `X_s` become sections of a power of `L` after
multiplication by a power of `s`, and their monomials show the growth. Conversely, if `L` has
maximal Iitaka dimension, then so has its pullback to a projective `X'` with a birational morphism
to `X`, which exists by Chow's lemma. By Kodaira's lemma a power of the pullback has a section with
affine nonvanishing locus contained in an open set over which `X' ⟶ X` is an isomorphism, and a
power of this section comes from `X`. This comparison is not formalized here.

If `X` has an ample class, then the definition agrees with Kodaira's characterization: if `X` is
irreducible and `c` is ample, then `a` is big exactly when, for some `n > 0`, the class `aⁿ * c⁻¹`
has a section that is not zero at the generic point (`LineBundleClass.IsAmple.isBig_iff`). On a
projective variety this says that a positive multiple of the divisor is the sum of an ample and an
effective divisor. For a big class `a` the class `aⁿ * c⁻¹` has such a section for every class `c`,
and the section can be chosen to vanish outside any given nonempty open set
(`LineBundleClass.IsBig.exists_nonvanishingLocus_le`).

Bigness only depends on the positive powers of a class, and the product of two big classes is big.
On an irreducible scheme ample classes are big, and the product of a big and a semiample class is
big. On an integral proper curve over a field a class is big exactly when its degree is positive
(`LineBundleClass.isBig_iff_eulerDegree_pos`). In particular the trivial class of such a curve is
semiample but not big.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsBig`: big line-bundle classes.
* `LineBundleClass.IsAmple.isBig`, `LineBundleClass.IsBig.mul`,
  `LineBundleClass.IsBig.mul_of_isSemiample`, `LineBundleClass.isBig_pow_iff`: closure properties.
* `LineBundleClass.IsBig.exists_nonvanishingLocus_le`: Kodaira's lemma.
* `LineBundleClass.IsAmple.isBig_iff`: bigness tested with an ample class.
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

/-- A line-bundle class `a` is **big** if a line bundle of class `aⁿ`, for some `n > 0`, has a
global section whose nonvanishing locus is dense and affine. On an integral scheme, proper over a
field, these are the classes of maximal Iitaka dimension. If the integral scheme has an ample class
`c`, they are the classes with a positive power of the form `c * m`, where `m` has a nonzero section
(`IsAmple.isBig_iff`). -/
def IsBig (a : LineBundleClass X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
    Dense (L.obj.nonvanishingLocus s : Set X) ∧ IsAffineOpen (L.obj.nonvanishingLocus s)

/-- Bigness unfolded. -/
theorem isBig_iff : a.IsBig ↔
    ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
      Dense (L.obj.nonvanishingLocus s : Set X) ∧ IsAffineOpen (L.obj.nonvanishingLocus s) :=
  Iff.rfl

/-- On an integral scheme a class is big exactly when a positive power of it has a nonzero global
section whose nonvanishing locus is affine. -/
theorem isBig_iff_exists_ne_zero [IsIntegral X] :
    a.IsBig ↔ ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
      s ≠ 0 ∧ IsAffineOpen (L.obj.nonvanishingLocus s) := by
  have (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
      Dense (L.obj.nonvanishingLocus s : Set X) ↔ s ≠ 0 := by
    rw [ne_eq, ← Modules.nonvanishingLocus_eq_bot_iff, ← ne_eq,
      TopologicalSpace.Opens.ne_bot_iff_nonempty]
    exact ⟨fun h ↦ h.nonempty, fun h ↦ (L.obj.nonvanishingLocus s).isOpen.dense h⟩
  simp only [isBig_iff, this]

/-- An ample class on an irreducible scheme is big. -/
theorem IsAmple.isBig [IrreducibleSpace X] (h : a.IsAmple) : a.IsBig := by
  obtain ⟨n, hn, L, hL, s, hx, hs⟩ := h.exists_isAffineOpen_nonvanishingLocus (genericPoint X)
  exact ⟨n, hn, L, hL, s, (L.obj.nonvanishingLocus s).isOpen.dense ⟨_, hx⟩, hs⟩

/-- If a positive power of `a` is big, then so is `a`. -/
theorem IsBig.of_pow {n : ℕ} (hn : 0 < n) (h : (a ^ n).IsBig) : a.IsBig := by
  obtain ⟨m, hm, L, hL, s, hs⟩ := h
  exact ⟨n * m, Nat.mul_pos hn hm, L, by rwa [pow_mul], s, hs⟩

/-- The product of a big class `a` and a class `b` is big if a positive power of `b` has a section
whose nonvanishing locus is dense. -/
theorem IsBig.mul_of_mk_eq_pow (ha : a.IsBig) {m : ℕ} (hm : 0 < m) {N : InvertibleSheaf X}
    (hN : LineBundleClass.mk N = b ^ m) {t : Γ(N.obj, ⊤)}
    (ht : Dense (N.obj.nonvanishingLocus t : Set X)) : (a * b).IsBig := by
  obtain ⟨n, hn, L, hL, s, hd, hs⟩ := ha
  -- Move both sections to the exponent `n * m` and multiply them.
  obtain ⟨L', hL'⟩ := mk_surjective (LineBundleClass.mk L ^ m)
  obtain ⟨s', hs'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hm hL' s
  obtain ⟨N', hN'⟩ := mk_surjective (LineBundleClass.mk N ^ n)
  obtain ⟨t', ht'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hn hN' t
  have hu : (L' ⊗ N').obj.nonvanishingLocus (Modules.tmulRight L'.obj t' s') =
      L.obj.nonvanishingLocus s ⊓ N.obj.nonvanishingLocus t :=
    (Modules.nonvanishingLocus_tmulRight s' t').trans (by rw [hs', ht'])
  refine ⟨n * m, Nat.mul_pos hn hm, L' ⊗ N', ?_, _, ?_, hu ▸ hs.inf_nonvanishingLocus le_top t⟩
  · rw [mk_tensorObj, hL', hN', hL, hN, ← pow_mul, ← pow_mul, mul_comm m n, mul_pow]
  · rw [hu, TopologicalSpace.Opens.coe_inf]
    exact hd.inter_of_isOpen_left ht (L.obj.nonvanishingLocus s).isOpen

/-- The product of two big classes is big. -/
theorem IsBig.mul (ha : a.IsBig) (hb : b.IsBig) : (a * b).IsBig := by
  obtain ⟨m, hm, N, hN, t, ht, -⟩ := hb
  exact ha.mul_of_mk_eq_pow hm hN ht

/-- Every positive power of a big class is big. -/
theorem IsBig.pow (h : a.IsBig) {n : ℕ} (hn : 0 < n) : (a ^ n).IsBig := by
  induction n, hn using Nat.le_induction with
  | base => rwa [Nat.succ_eq_add_one, zero_add, pow_one]
  | succ n _ ih => exact pow_succ a n ▸ ih.mul h

/-- A positive power `aⁿ` is big exactly when `a` is. -/
@[simp]
theorem isBig_pow_iff {n : ℕ} (hn : 0 < n) : (a ^ n).IsBig ↔ a.IsBig :=
  ⟨.of_pow hn, fun h ↦ h.pow hn⟩

/-- On an irreducible scheme, the product of a big class and a semiample class is big. -/
theorem IsBig.mul_of_isSemiample [IrreducibleSpace X] (ha : a.IsBig) (hb : b.IsSemiample) :
    (a * b).IsBig := by
  obtain ⟨m, hm, hgen⟩ := isSemiample_iff.mp hb
  obtain ⟨N, hN, hgen⟩ := isGloballyGenerated_iff.mp hgen
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen (genericPoint X)
  exact ha.mul_of_mk_eq_pow hm hN ((N.obj.nonvanishingLocus t).isOpen.dense ⟨_, ht⟩)

/-- Let `s` be a section of a line bundle of class `aⁿ`, with `n > 0`, whose nonvanishing locus is
affine. If the preimage of this locus under an affine morphism `f` is dense, then the pullback of
`a` along `f` is big. -/
theorem isBig_pullback_of_isAffineOpen (f : Y ⟶ X) [IsAffineHom f] {n : ℕ} (hn : 0 < n)
    {L : InvertibleSheaf X} (hL : mk L = a ^ n) {s : Γ(L.obj, ⊤)}
    (hs : IsAffineOpen (L.obj.nonvanishingLocus s))
    (hd : Dense (f ⁻¹ᵁ L.obj.nonvanishingLocus s : Set Y)) : (pullback f a).IsBig := by
  have h := Scheme.Hom.nonvanishingLocus_pullbackSections f s
  exact ⟨n, hn, (InvertibleSheaf.pullback f).obj L, by rw [← pullback_mk, hL, pullback_pow],
    f.pullbackSections L.obj ⊤ s, h ▸ hd, h ▸ hs.preimage f⟩

/-- Along an isomorphism of schemes, the pullback of a class is big exactly when the class is. -/
@[simp]
theorem isBig_pullback_iff_of_isIso (f : Y ⟶ X) [IsIso f] :
    (pullback f a).IsBig ↔ a.IsBig := by
  have key {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIso f] {a : LineBundleClass X} (h : a.IsBig) :
      (pullback f a).IsBig := by
    obtain ⟨n, hn, L, hL, s, hd, hs⟩ := h
    exact isBig_pullback_of_isAffineOpen f hn hL hs (hd.preimage f.homeomorph.isOpenMap)
  refine ⟨fun h ↦ ?_, key f⟩
  simpa only [pullback_comp, IsIso.inv_hom_id, pullback_id] using key (inv f) h

/-- **Kodaira's lemma.** Let `a` be a big class on an irreducible, quasi-compact and quasi-separated
scheme and `c` any class. Then some positive power `aⁿ` is the product of `c` and the class of a
line bundle with a section whose nonvanishing locus is dense and contained in a given nonempty open
set `U`. -/
theorem IsBig.exists_nonvanishingLocus_le [IrreducibleSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] (ha : a.IsBig) (c : LineBundleClass X) {U : X.Opens}
    (hU : (U : Set X).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ ∃ (M : InvertibleSheaf X) (_ : a ^ n = c * mk M) (s : Γ(M.obj, ⊤)),
      Dense (M.obj.nonvanishingLocus s : Set X) ∧ M.obj.nonvanishingLocus s ≤ U := by
  obtain ⟨n, hn, L, hL, s, hd, hs⟩ := ha
  have : Nonempty U := hU.to_subtype
  have : Nonempty (L.obj.nonvanishingLocus s) := hd.nonempty.to_subtype
  have hη : genericPoint X ∈ L.obj.nonvanishingLocus s := Scheme.genericPoint_mem _
  -- Over the affine open `X_s`, the inverse of `c` has a section `f • r` vanishing outside `U` but
  -- not at the generic point.
  obtain ⟨K, hK⟩ := mk_surjective c⁻¹
  obtain ⟨r, hr⟩ := K.obj.exists_mem_nonvanishingLocus_of_isAffineOpen hs hη
  obtain ⟨f, hfU, hf⟩ := hs.exists_basicOpen_le ⟨_, Scheme.genericPoint_mem U⟩ hη
  have hfr := Modules.nonvanishingLocus_smul f r
  -- Its product with a power of `s` extends to `X`.
  have := InvertibleSheaf.isQuasicoherent_obj K
  obtain ⟨m, ⟨t, ht⟩, hm⟩ := ((Modules.eventually_exists_map_eq_tmulRight_tensorPowSection K.obj
    (U := ⊤) (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) s (f • r)).and
      (Filter.eventually_gt_atTop 0)).exists
  have hu : ((K ⊗ L.objTensorPow m) ⊗ L).obj.nonvanishingLocus (Modules.tmulRight _ s t) =
      X.basicOpen f ⊓ K.obj.nonvanishingLocus r :=
    (Modules.nonvanishingLocus_tmulRight_of_map_eq _ hm s (f • r) t ht).trans hfr
  refine ⟨n * (m + 1), by positivity, (K ⊗ L.objTensorPow m) ⊗ L, ?_, _,
    hu ▸ (X.basicOpen f ⊓ K.obj.nonvanishingLocus r).isOpen.dense ⟨_, hf, hr⟩,
    hu.trans_le (inf_le_left.trans hfU)⟩
  rw [mk_tensorObj, mk_tensorObj, mk_objTensorPow, hK, hL, mul_assoc, ← pow_succ, ← pow_mul,
    mul_inv_cancel_left]

/-- **Bigness in terms of an ample class.** If `c` is an ample class on an irreducible scheme, then
`a` is big exactly when some positive power `aⁿ` is the product of `c` and the class of a line
bundle with a section whose nonvanishing locus is dense. -/
theorem IsAmple.isBig_iff [IrreducibleSpace X] {c : LineBundleClass X} (hc : c.IsAmple) :
    a.IsBig ↔ ∃ n : ℕ, 0 < n ∧ ∃ (M : InvertibleSheaf X) (_ : a ^ n = c * LineBundleClass.mk M)
      (s : Γ(M.obj, ⊤)), Dense (M.obj.nonvanishingLocus s : Set X) := by
  have := hc.compactSpace
  have := hc.quasiSeparatedSpace
  refine ⟨fun ha ↦ ?_, fun ⟨n, hn, M, hM, s, hs⟩ ↦ .of_pow hn ?_⟩
  · obtain ⟨n, hn, M, hM, s, hs, -⟩ := ha.exists_nonvanishingLocus_le c (U := ⊤) Set.univ_nonempty
    exact ⟨n, hn, M, hM, s, hs⟩
  · exact hM ▸ hc.isBig.mul_of_mk_eq_pow one_pos (pow_one _).symm hs

/-! ### Curves -/

section Curve

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))] [Nontrivial X]

/-- A big class on an integral proper curve has positive degree. -/
theorem IsBig.eulerDegree_pos (ha : a.IsBig) : 0 < eulerDegree k a := by
  have := isProjectiveOver_of_topologicalKrullDim_le_one (k := k) (X := X)
    ((relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance)
  obtain ⟨A, hA⟩ := IsProjectiveOver.exists_isAmple k X
  obtain ⟨n, -, M, hM, s, hs⟩ := hA.isBig_iff.mp ha
  have h := congrArg (eulerDegree k) hM
  rw [eulerDegree_pow_of_isIntegral, eulerDegree_mul_of_isIntegral, eulerDegree_mk k M] at h
  have hM₀ := M.eulerDegree_nonneg_of_ne_zero k s
    (by rintro rfl; simpa [Modules.nonvanishingLocus_zero] using hs.nonempty)
  have hA₀ := hA.eulerDegree_pos k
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
