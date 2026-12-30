/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Big.Basic
import TauCeti.Algebra.Group.Submonoid.BigOperators
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
import TauCeti.Topology.Sober

/-!
# The exceptional locus of a line-bundle class

Let `a` be a line-bundle class on a scheme `X`. Its *exceptional locus*
(`LineBundleClass.exceptionalLocus`) is the closure of the union of the integral closed subschemes
`Z` of `X` to which the restriction of `a` is not big. On a Noetherian scheme the union is already
closed (`LineBundleClass.mem_exceptionalLocus_iff`).

For a nef line bundle `L` on a projective scheme over a field, the restriction of `L` to a
subvariety `Z` of dimension `d` is big exactly when the intersection number `(Lᵈ · Z)` is positive,
so this is the union of the subvarieties with `(Lᵈ · Z) = 0`, as in Keel's definition. That
comparison is not proved here, except that curves of nonpositive degree lie in the exceptional locus
(`LineBundleClass.range_subset_exceptionalLocus_of_intersectionNumber_nonpos`, in
`TauCeti/AlgebraicGeometry/LineBundle/Big/Curve.lean`). A closed point is never one of the
subschemes `Z`, because every class on it is ample.

If the nonvanishing locus of a section `s` of a positive power of `a` is affine, then the
exceptional locus is contained in the zeros of `s`
(`LineBundleClass.exceptionalLocus_subset_compl_nonvanishingLocus`). For an integral `X` it follows
that the exceptional locus is all of `X` exactly when `a` is not big. For example, the exceptional
locus of the trivial class of an integral proper curve over a field is the whole curve, by
`LineBundleClass.isBig_iff_eulerDegree_pos`. The exceptional locus is also contained in the zeros of
`s` if a power of `a` is the product of an ample class and the class of a line bundle with the
section `s` (`LineBundleClass.exceptionalLocus_subset_compl_nonvanishingLocus_of_isAmple_mul`).

The union is closed for the following reason. If `a` is big on the closure `W` of a point `η`, then
the subvarieties of `W` on which `a` is not big are contained in the zeros of a section not
vanishing at `η`. So `η` has a neighbourhood containing no specialization `y` of `η` such that `a`
is not big on the closure of `y`. In a Noetherian quasi-sober space a set of points with this
property has as closure the set of its specializations
(`TauCeti.exists_mem_specializes_of_mem_closure`).

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.exceptionalLocus`: the exceptional locus, a closed
  subset of `X`. `LineBundleClass.exceptionalLocus_def` states the definition.
* `LineBundleClass.exceptionalLocus_le_iff`: it is the smallest closed subset containing the
  integral closed subschemes on which the class is not big.
* `LineBundleClass.mem_exceptionalLocus_iff`: on a Noetherian scheme, it is their union.
* `LineBundleClass.exceptionalLocus_subset_compl_nonvanishingLocus`,
  `LineBundleClass.exceptionalLocus_subset_compl_nonvanishingLocus_of_isAmple_mul`: bounds by the
  zeros of a section.
* `LineBundleClass.notMem_exceptionalLocus_mul`: a point outside the exceptional locus of `a` at
  which `b` is semiample lies outside the exceptional locus of `a * b`.
* `LineBundleClass.notMem_exceptionalLocus_prod_pow`: at a point at which all the classes `d i` are
  semiample, the same holds for all products of positive powers of the `d i` as soon as the point
  lies outside the exceptional locus of one product of powers of them.
* `LineBundleClass.image_exceptionalLocus_pullback_subset`: restriction to a closed subscheme.
* `LineBundleClass.exceptionalLocus_pow`: positive powers have the same exceptional locus.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. 149 (1999), 253–286, Definition 0.1.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.4.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Theorem 2.2.16, for the characterization of nef and big line bundles by intersection
  numbers.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y Z : Scheme.{u}} {a : LineBundleClass X}

/-- The **exceptional locus** of a line-bundle class `a` on `X`: the closure of the union of the
integral closed subschemes of `X` to which the restriction of `a` is not big. -/
def exceptionalLocus (a : LineBundleClass X) : Closeds X :=
  .closure {x | ¬ (pullback (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a).IsBig}

/-- The exceptional locus is the closure of the set of points `x` such that the class is not big on
the reduced closure of `x`. -/
theorem exceptionalLocus_def (a : LineBundleClass X) :
    a.exceptionalLocus = .closure
      {x | ¬ (pullback (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a).IsBig} :=
  (rfl)

/-- The exceptional locus contains every integral closed subscheme on which the class is not
big. -/
theorem range_subset_exceptionalLocus (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (h : ¬ (pullback i a).IsBig) : Set.range i ⊆ a.exceptionalLocus := by
  rw [← Set.image_univ, ← (genericPoint_spec Z).def]
  refine (image_closure_subset_closure_image i.continuous).trans
    (closure_minimal ?_ a.exceptionalLocus.isClosed)
  rw [Set.image_singleton, Set.singleton_subset_iff, SetLike.mem_coe, exceptionalLocus_def,
    Closeds.mem_closure]
  refine subset_closure ?_
  -- `Z` is the reduced closure of the image of its generic point.
  obtain ⟨e, _, he⟩ := i.exists_isIso_subschemeι_closure_genericPoint
  rwa [Set.mem_ofPred_eq, ← isBig_pullback_iff_of_isIso e, pullback_comp, he]

/-- The exceptional locus is the smallest closed set containing the integral closed subschemes on
which the class is not big. -/
theorem exceptionalLocus_le_iff {C : Closeds X} :
    a.exceptionalLocus ≤ C ↔ ∀ (Z : Scheme.{u}) [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i],
      ¬ (pullback i a).IsBig → Set.range i ⊆ C := by
  refine ⟨fun h Z _ i _ hi ↦ (range_subset_exceptionalLocus i hi).trans
    (SetLike.coe_subset_coe.mpr h), fun h ↦ ?_⟩
  rw [exceptionalLocus_def, Closeds.closure_le]
  intro x hx
  rw [Set.mem_ofPred_eq] at hx
  exact h _ _ hx
    ((mem_range_subschemeι_vanishingIdeal_closure_singleton_iff x x).mpr specializes_rfl)

/-- If `a` is big on every integral closed subscheme on which `b` is, then the exceptional locus of
`a` is contained in that of `b`. -/
theorem exceptionalLocus_le_of_forall_isBig {b : LineBundleClass X}
    (h : ∀ (Z : Scheme.{u}) [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i],
      (pullback i b).IsBig → (pullback i a).IsBig) : a.exceptionalLocus ≤ b.exceptionalLocus :=
  exceptionalLocus_le_iff.mpr fun Z _ i _ hi ↦ range_subset_exceptionalLocus i (mt (h Z i) hi)

/-- A positive power of a class has the same exceptional locus. -/
@[simp]
theorem exceptionalLocus_pow {n : ℕ} (hn : 0 < n) :
    (a ^ n).exceptionalLocus = a.exceptionalLocus :=
  le_antisymm
    (exceptionalLocus_le_of_forall_isBig fun Z _ i _ h ↦ by
      rwa [pullback_pow, isBig_pow_iff hn])
    (exceptionalLocus_le_of_forall_isBig fun Z _ i _ h ↦ by
      rwa [pullback_pow, isBig_pow_iff hn] at h)

/-- The exceptional locus of an ample class is empty. -/
theorem IsAmple.exceptionalLocus_eq_bot (h : a.IsAmple) : a.exceptionalLocus = ⊥ :=
  le_bot_iff.mp (exceptionalLocus_le_iff.mpr fun _ _ i _ hi ↦ (hi (h.pullback i).isBig).elim)

/-- No point lies in the exceptional locus of an ample class. -/
theorem IsAmple.notMem_exceptionalLocus (h : a.IsAmple) (x : X) : x ∉ a.exceptionalLocus := by
  rw [h.exceptionalLocus_eq_bot, ← SetLike.mem_coe, Closeds.coe_bot]
  exact Set.notMem_empty x

/-- A point outside the exceptional locus of `a` at which `b` is semiample lies outside the
exceptional locus of `a * b`. -/
theorem notMem_exceptionalLocus_mul {b : LineBundleClass X} {x : X} (ha : x ∉ a.exceptionalLocus)
    (hb : b ∈ semiampleClassesAt x) : x ∉ (a * b).exceptionalLocus := by
  obtain ⟨m, hm, M, hM, t, ht⟩ := mem_semiampleClassesAt.mp hb
  -- On an integral closed subscheme on which `a * b` is not big, `a` is not big or `t` vanishes.
  have H : (a * b).exceptionalLocus ≤
      a.exceptionalLocus ⊔ (M.obj.nonvanishingLocus t).compl := by
    refine exceptionalLocus_le_iff.mpr fun Z _ i _ hi ↦ ?_
    rw [Closeds.coe_sup, Opens.coe_compl]
    by_cases hZ : (pullback i a).IsBig
    · rintro _ ⟨z, rfl⟩
      refine .inr fun hz ↦ hi ?_
      rw [pullback_mul]
      exact hZ.mul_of_mem_semiampleClassesAt
        (pullback_mem_semiampleClassesAt (mem_semiampleClassesAt.mpr ⟨m, hm, M, hM, t, hz⟩))
    · exact (range_subset_exceptionalLocus i hZ).trans Set.subset_union_left
  rw [← SetLike.coe_subset_coe, Closeds.coe_sup, Opens.coe_compl] at H
  exact fun hx ↦ (H hx).elim ha fun h ↦ h ht

/-- Multiplying by a semiample class does not enlarge the exceptional locus. -/
theorem IsSemiample.exceptionalLocus_mul_le {b : LineBundleClass X} (hb : b.IsSemiample) :
    (a * b).exceptionalLocus ≤ a.exceptionalLocus :=
  fun x hx ↦ by_contra fun ha ↦ notMem_exceptionalLocus_mul ha (hb.mem_semiampleClassesAt x) hx

/-- If a section of a line bundle of class `aⁿ`, with `n > 0`, has affine nonvanishing locus, then
the exceptional locus of `a` is contained in the zero locus of the section. -/
theorem exceptionalLocus_subset_compl_nonvanishingLocus {n : ℕ} (hn : 0 < n)
    {L : InvertibleSheaf X} (hL : mk L = a ^ n) {s : Γ(L.obj, ⊤)}
    (hs : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    (a.exceptionalLocus : Set X) ⊆ (L.obj.nonvanishingLocus s : Set X)ᶜ := by
  rw [← Opens.coe_compl, SetLike.coe_subset_coe, exceptionalLocus_le_iff]
  intro Z _ i _ hi
  rw [Opens.coe_compl]
  rintro _ ⟨z, rfl⟩ hz
  exact hi (isBig_pullback_of_isAffineOpen i hn hL (hs.preimage i)
    ((i ⁻¹ᵁ L.obj.nonvanishingLocus s).isOpen.dense ⟨z, hz⟩))

/-- Let `aⁿ = c * m` with `c` ample. Then the exceptional locus of `a` is contained in the zero
locus of every section of a line bundle of class `m`. -/
theorem exceptionalLocus_subset_compl_nonvanishingLocus_of_isAmple_mul {c : LineBundleClass X}
    (hc : c.IsAmple) {n : ℕ} {M : InvertibleSheaf X} (h : a ^ n = c * LineBundleClass.mk M)
    (s : Γ(M.obj, ⊤)) :
    (a.exceptionalLocus : Set X) ⊆ (M.obj.nonvanishingLocus s : Set X)ᶜ := by
  intro x hx hs
  -- For large `k` the class `a * c ^ k` is ample, and its product with `m ^ k` is a positive power
  -- of `a`, also if `n = 0`.
  obtain ⟨k, hk⟩ := ((isRelativelyAmple_of_isAffineHom (𝟙 X)
    a).eventually_isAmple_mul_pullback_pow hc).exists
  rw [pullback_id] at hk
  have hpow : a ^ (n * k + 1) = a * c ^ k * LineBundleClass.mk M ^ k := by
    rw [pow_succ', pow_mul, h, mul_pow, mul_assoc]
  rw [← exceptionalLocus_pow (Nat.succ_pos (n * k)), hpow] at hx
  exact notMem_exceptionalLocus_mul (hk.notMem_exceptionalLocus x)
    (pow_mem (mk_mem_semiampleClassesAt hs) k) hx

/-- **The exceptional locus of an unweighted product.** Let `d i` be finitely many classes that are
semiample at `x`, for instance because each has a global section that does not vanish there. If `x`
lies outside the exceptional locus of one product of powers of the `d i`, for instance because this
product is ample, then it lies outside the exceptional locus of every product of positive powers of
the `d i`. -/
theorem notMem_exceptionalLocus_prod_pow {ι : Type*} {s : Finset ι} {d : ι → LineBundleClass X}
    {v w : ι → ℕ} (hv : ∀ i ∈ s, 0 < v i) {x : X}
    (hw : x ∉ (∏ i ∈ s, d i ^ w i).exceptionalLocus) (hx : ∀ i ∈ s, d i ∈ semiampleClassesAt x) :
    x ∉ (∏ i ∈ s, d i ^ v i).exceptionalLocus := by
  obtain ⟨n, hn, b, hb, h⟩ := (semiampleClassesAt x).exists_mem_prod_pow_pow_eq_mul w hv hx
  rw [← exceptionalLocus_pow hn, h]
  exact notMem_exceptionalLocus_mul hw hb

/-- On an integral scheme, the exceptional locus of a class is the whole scheme exactly when the
class is not big. -/
theorem exceptionalLocus_eq_top_iff [IsIntegral X] : a.exceptionalLocus = ⊤ ↔ ¬ a.IsBig := by
  refine ⟨fun h ha ↦ ?_, fun h ↦ top_unique fun x _ ↦
    range_subset_exceptionalLocus (𝟙 X) (by rwa [pullback_id]) ⟨x, by simp⟩⟩
  obtain ⟨n, hn, L, hL, s, hd, hs⟩ := isBig_iff.mp ha
  obtain ⟨x, hx⟩ := hd.nonempty
  exact exceptionalLocus_subset_compl_nonvanishingLocus hn hL hs (by simp [h]) hx

/-- The exceptional locus of the restriction of a class to a closed subscheme is contained in the
exceptional locus. -/
theorem image_exceptionalLocus_pullback_subset (i : Y ⟶ X) [IsClosedImmersion i] :
    i '' (pullback i a).exceptionalLocus ⊆ a.exceptionalLocus := by
  rw [Set.image_subset_iff, ← Closeds.coe_preimage _ i.continuous, SetLike.coe_subset_coe,
    exceptionalLocus_le_iff]
  intro Z _ j _ hj
  rw [pullback_comp] at hj
  rw [Closeds.coe_preimage]
  rintro _ ⟨z, rfl⟩
  exact range_subset_exceptionalLocus (j ≫ i) hj ⟨z, Scheme.Hom.comp_apply j i z⟩

/-- **The union of the subvarieties on which a class is not big is closed.** On a Noetherian
scheme, every point of the exceptional locus lies on an integral closed subscheme on which the
class is not big. -/
theorem mem_exceptionalLocus_iff [NoetherianSpace X] {x : X} :
    x ∈ a.exceptionalLocus ↔ ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (i : Z ⟶ X)
      (_ : IsClosedImmersion i), ¬ (pullback i a).IsBig ∧ x ∈ Set.range i := by
  refine ⟨fun hx ↦ ?_, fun ⟨Z, _, i, _, hi, hx⟩ ↦ range_subset_exceptionalLocus i hi hx⟩
  rw [exceptionalLocus_def, Closeds.mem_closure] at hx
  set S := {x | ¬ (pullback (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a).IsBig}
    with hS
  -- Every point outside `S` has a neighbourhood containing none of its specializations in `S`.
  suffices h : ∀ η ∉ S, ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ y ∈ S, η ⤳ y → y ∉ U by
    obtain ⟨y, hy, hyx⟩ := TauCeti.exists_mem_specializes_of_mem_closure h hx
    rw [hS, Set.mem_ofPred_eq] at hy
    exact ⟨_, inferInstance, _, inferInstance, hy,
      (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff y x).mpr hyx⟩
  intro η hη
  rw [hS, Set.mem_ofPred_eq, not_not] at hη
  -- If `a` is big on the closure of `η`, then it is big on every integral closed subscheme of it
  -- which meets the nonvanishing locus of a suitable section.
  let W := vanishingIdeal ⟨closure {η}, isClosed_closure⟩
  obtain ⟨n, hn, L, hL, s, hd, hs⟩ := isBig_iff.mp hη
  obtain ⟨U, hU, hUs⟩ := W.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp
    (L.obj.nonvanishingLocus s).isOpen
  have hsub := exceptionalLocus_subset_compl_nonvanishingLocus hn hL hs
  refine ⟨U, hU, ?_, fun y hy hηy hyU ↦ ?_⟩
  · rw [← subschemeι_genericPoint_vanishingIdeal_closure_singleton η, ← Set.mem_preimage, hUs]
    have : Nonempty (L.obj.nonvanishingLocus s) := hd.nonempty.to_subtype
    exact Scheme.genericPoint_mem (L.obj.nonvanishingLocus s)
  · rw [hS, Set.mem_ofPred_eq] at hy
    have hle : W ≤ vanishingIdeal ⟨closure {y}, isClosed_closure⟩ :=
      vanishingIdeal_antimono hηy.closure_subset
    obtain ⟨v, hv⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff y y).mpr
      specializes_rfl
    refine hsub (range_subset_exceptionalLocus (inclusion hle) ?_ ⟨v, rfl⟩) ?_
    · rwa [pullback_comp, inclusion_subschemeι]
    · rwa [← hUs, Set.mem_preimage, ← Scheme.Hom.comp_apply, inclusion_subschemeι, hv]

end TauCeti.AlgebraicGeometry.LineBundleClass
