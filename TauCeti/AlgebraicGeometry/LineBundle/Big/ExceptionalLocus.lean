/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Big.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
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
(`LineBundleClass.range_subset_exceptionalLocus_of_intersectionNumber_nonpos`). A closed point is
never one of the subschemes `Z`, because every class on it is ample.

If the nonvanishing locus of a section `s` of a positive power of `a` is affine, then the
exceptional locus is contained in the zeros of `s`
(`LineBundleClass.exceptionalLocus_subset_compl_nonvanishingLocus`). For an integral `X` it follows
that the exceptional locus is all of `X` exactly when `a` is not big. For example, the exceptional
locus of the trivial class of an integral proper curve over a field is the whole curve, by
`LineBundleClass.isBig_iff_eulerDegree_pos`. The exceptional locus is also contained in the zeros of
`s` if a positive power of `a` is the product of an ample class and the class of a line bundle with
the section `s` (`LineBundleClass.IsAmple.exceptionalLocus_subset`).

The union is closed for the following reason. If `a` is big on the closure `W` of a point `η`, then
the subvarieties of `W` on which `a` is not big are contained in the zeros of a section not
vanishing at `η`. So `η` has a neighbourhood containing no specialization `y` of `η` such that `a`
is not big on the closure of `y`. In a Noetherian space a set of points with this property has as
closure the set of its specializations
(`TopologicalSpace.NoetherianSpace.exists_mem_specializes_of_mem_closure`).

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.exceptionalLocus`: the exceptional locus, a closed
  subset of `X`.
* `LineBundleClass.exceptionalLocus_le_iff`: it is the smallest closed subset containing the
  integral closed subschemes on which the class is not big.
* `LineBundleClass.mem_exceptionalLocus_iff`: on a Noetherian scheme, it is their union.
* `LineBundleClass.exceptionalLocus_subset_compl_nonvanishingLocus`,
  `LineBundleClass.IsAmple.exceptionalLocus_subset`: bounds by the zeros of a section.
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

/-- The exceptional locus contains every integral closed subscheme on which the class is not
big. -/
theorem range_subset_exceptionalLocus (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (h : ¬ (pullback i a).IsBig) : Set.range i ⊆ a.exceptionalLocus := by
  rw [← Set.image_univ, ← (genericPoint_spec Z).def]
  refine (image_closure_subset_closure_image i.continuous).trans (closure_mono ?_)
  -- `Z` is the reduced closure of the image of its generic point.
  obtain ⟨e, _, he⟩ := i.exists_isIso_subschemeι_closure_genericPoint
  rwa [Set.image_singleton, Set.singleton_subset_iff, Set.mem_ofPred_eq,
    ← isBig_pullback_iff_of_isIso e, pullback_comp, he]

/-- The exceptional locus is the smallest closed set containing the integral closed subschemes on
which the class is not big. -/
theorem exceptionalLocus_le_iff {C : Closeds X} :
    a.exceptionalLocus ≤ C ↔ ∀ (Z : Scheme.{u}) [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i],
      ¬ (pullback i a).IsBig → Set.range i ⊆ C := by
  refine ⟨fun h Z _ i _ hi ↦ (range_subset_exceptionalLocus i hi).trans h, fun h ↦ ?_⟩
  exact closure_minimal (fun x hx ↦ h _ _ hx
    ((mem_range_subschemeι_vanishingIdeal_closure_singleton_iff x x).mpr specializes_rfl))
    C.isClosed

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

/-- Multiplying by a semiample class does not enlarge the exceptional locus. -/
theorem IsSemiample.exceptionalLocus_mul_le {b : LineBundleClass X} (hb : b.IsSemiample) :
    (a * b).exceptionalLocus ≤ a.exceptionalLocus :=
  exceptionalLocus_le_of_forall_isBig fun Z _ i _ h ↦ by
    rw [pullback_mul]; exact h.mul_of_isSemiample (hb.pullback i)

/-- If a section of a line bundle of class `aⁿ`, with `n > 0`, has affine nonvanishing locus, then
the exceptional locus of `a` is contained in the zero locus of the section. -/
theorem exceptionalLocus_subset_compl_nonvanishingLocus {n : ℕ} (hn : 0 < n)
    {L : InvertibleSheaf X} (hL : mk L = a ^ n) {s : Γ(L.obj, ⊤)}
    (hs : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    (a.exceptionalLocus : Set X) ⊆ (L.obj.nonvanishingLocus s : Set X)ᶜ := by
  refine exceptionalLocus_le_iff (C := (L.obj.nonvanishingLocus s).compl).mpr fun Z _ i _ hi ↦ ?_
  rintro _ ⟨z, rfl⟩ hz
  exact hi (isBig_pullback_of_isAffineOpen i hn hL hs
    ((i ⁻¹ᵁ L.obj.nonvanishingLocus s).isOpen.dense ⟨z, hz⟩))

/-- Let `aⁿ = c * m` with `n > 0` and `c` ample. Then the exceptional locus of `a` is contained in
the zero locus of every section of a line bundle of class `m`. -/
theorem IsAmple.exceptionalLocus_subset {c : LineBundleClass X} (hc : c.IsAmple) {n : ℕ}
    (hn : 0 < n) {M : InvertibleSheaf X} (h : a ^ n = c * LineBundleClass.mk M) (s : Γ(M.obj, ⊤)) :
    (a.exceptionalLocus : Set X) ⊆ (M.obj.nonvanishingLocus s : Set X)ᶜ := by
  refine exceptionalLocus_le_iff (C := (M.obj.nonvanishingLocus s).compl).mpr fun Z _ i _ hi ↦ ?_
  rintro _ ⟨z, rfl⟩ hz
  refine hi ((hc.pullback i).isBig_iff.mpr ⟨n, hn, (InvertibleSheaf.pullback i).obj M,
    by rw [← pullback_pow, h, pullback_mul, pullback_mk], i.pullbackSections M.obj ⊤ s, ?_⟩)
  exact ((i ⁻¹ᵁ M.obj.nonvanishingLocus s).isOpen.dense ⟨z, hz⟩).mono
    (Scheme.Hom.nonvanishingLocus_pullbackSections i s).ge

/-- The exceptional locus of an ample class is empty. -/
theorem IsAmple.exceptionalLocus_eq_bot (h : a.IsAmple) : a.exceptionalLocus = ⊥ :=
  le_bot_iff.mp (exceptionalLocus_le_iff.mpr fun _ _ i _ hi ↦ (hi (h.pullback i).isBig).elim)

/-- On an integral scheme, the exceptional locus of a class is the whole scheme exactly when the
class is not big. -/
theorem exceptionalLocus_eq_top_iff [IsIntegral X] : a.exceptionalLocus = ⊤ ↔ ¬ a.IsBig := by
  refine ⟨fun h ha ↦ ?_, fun h ↦ top_unique fun x _ ↦
    range_subset_exceptionalLocus (𝟙 X) (by rwa [pullback_id]) ⟨x, rfl⟩⟩
  obtain ⟨n, hn, L, hL, s, hd, hs⟩ := isBig_iff.mp ha
  obtain ⟨x, hx⟩ := hd.nonempty
  exact exceptionalLocus_subset_compl_nonvanishingLocus hn hL hs (h.ge (Set.mem_univ x)) hx

/-- The exceptional locus of the restriction of a class to a closed subscheme is contained in the
exceptional locus. -/
theorem image_exceptionalLocus_pullback_subset (i : Y ⟶ X) [IsClosedImmersion i] :
    i '' (pullback i a).exceptionalLocus ⊆ a.exceptionalLocus := by
  rw [Set.image_subset_iff]
  refine exceptionalLocus_le_iff (C := a.exceptionalLocus.preimage i.continuous).mpr
    fun Z _ j _ hj ↦ ?_
  rw [pullback_comp] at hj
  rintro _ ⟨z, rfl⟩
  exact range_subset_exceptionalLocus (j ≫ i) hj ⟨z, rfl⟩

/-- **The union of the subvarieties on which a class is not big is closed.** On a Noetherian
scheme, every point of the exceptional locus lies on an integral closed subscheme on which the
class is not big. -/
theorem mem_exceptionalLocus_iff [NoetherianSpace X] {x : X} :
    x ∈ a.exceptionalLocus ↔ ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (i : Z ⟶ X)
      (_ : IsClosedImmersion i), ¬ (pullback i a).IsBig ∧ x ∈ Set.range i := by
  refine ⟨fun hx ↦ ?_, fun ⟨Z, _, i, _, hi, hx⟩ ↦ range_subset_exceptionalLocus i hi hx⟩
  suffices h : _ from
    have ⟨y, hy, hyx⟩ := NoetherianSpace.exists_mem_specializes_of_mem_closure h hx
    ⟨_, inferInstance, _, inferInstance, hy,
      (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff y x).mpr hyx⟩
  intro η hη
  -- If `a` is big on the closure of `η`, then it is big on every integral closed subscheme of it
  -- which meets the nonvanishing locus of a suitable section.
  let W := vanishingIdeal ⟨closure {η}, isClosed_closure⟩
  obtain ⟨n, hn, L, hL, s, hd, hs⟩ := isBig_iff.mp (not_not.mp hη)
  obtain ⟨U, hU, hUs⟩ := W.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp
    (L.obj.nonvanishingLocus s).isOpen
  have hsub := exceptionalLocus_subset_compl_nonvanishingLocus hn hL hs
  refine ⟨U, hU, ?_, fun y hy hηy hyU ↦ ?_⟩
  · rw [← subschemeι_genericPoint_vanishingIdeal_closure_singleton η, ← Set.mem_preimage, hUs]
    have : Nonempty (L.obj.nonvanishingLocus s) := hd.nonempty.to_subtype
    exact Scheme.genericPoint_mem (L.obj.nonvanishingLocus s)
  · have hle : W ≤ vanishingIdeal ⟨closure {y}, isClosed_closure⟩ :=
      vanishingIdeal_antimono hηy.closure_subset
    obtain ⟨v, hv⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff y y).mpr
      specializes_rfl
    refine hsub (range_subset_exceptionalLocus (inclusion hle) ?_ ⟨v, rfl⟩) ?_
    · rwa [pullback_comp, inclusion_subschemeι]
    · rwa [← hUs, Set.mem_preimage, ← Scheme.Hom.comp_apply, inclusion_subschemeι, hv]

/-- An integral closed curve on which a class has nonpositive degree lies in the exceptional locus
of the class. -/
theorem range_subset_exceptionalLocus_of_intersectionNumber_nonpos (k : Type u) [Field k]
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (i : C ⟶ X) [IsClosedImmersion i] (hC : topologicalKrullDim C = 1)
    (h : intersectionNumber k i a ≤ 0) : Set.range i ⊆ a.exceptionalLocus := by
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have : Nontrivial C := TauCeti.nontrivial_of_topologicalKrullDim_pos (by rw [hC]; decide)
  rw [intersectionNumber_def] at h
  exact range_subset_exceptionalLocus i fun hi ↦ h.not_gt (hi.eulerDegree_pos k)

end TauCeti.AlgebraicGeometry.LineBundleClass
