/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# Nonzero sections and degree on integral curves

On a proper integral curve a line bundle with a nonzero global section has nonnegative
Euler-characteristic degree. Its degree is zero exactly when its class is trivial. The
curve may be singular and the ground field need not be algebraically closed.
Properness and the dimension bound give finite-dimensionality of the structure sheaf
cohomology, so no cohomological hypothesis is required. In nonpositive degree each
section vanishes everywhere or nowhere, and so does the pullback of a section from another scheme.

The zero divisor of a section gives these conclusions by its finite length
(`InvertibleSheaf.isFinite_and_eulerDegree_eq_finrank_zeroIdealSheaf`). The length also bounds the
number of zeros: among more than `deg L` distinct points, a nonzero section of `L` does not vanish
at one (`InvertibleSheaf.exists_notMem_support_zeroIdealSheaf_of_eulerDegree_lt`). This is the
section-theoretic input to positivity of ample line bundles on proper curves.

## References

* The Stacks Project, Section 33.44, *Degrees on curves* (Tag 0AYQ).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

section
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
  (L : InvertibleSheaf X)

/-- On a proper integral curve, the degree of a line bundle is the length over the ground field of
the zero scheme of any nonzero section, which is finite. -/
theorem isFinite_and_eulerDegree_eq_finrank_zeroIdealSheaf {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    IsFinite ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of k)) ∧
      L.eulerDegree k =
        ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of k)).finrank default := by
  have hI := L.isEffectiveCartier_zeroIdealSheaf hs
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    ((relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance)
  have := hI.isFinite_subschemeι_comp (f := X ↘ Spec (.of k))
  have hdegree := hI.eulerDegree_inv_mk_toInvertibleSheaf k _ default
  rw [L.mk_toInvertibleSheaf_zeroIdealSheaf hs, inv_inv, LineBundleClass.eulerDegree_mk] at hdegree
  exact ⟨this, hdegree⟩

/-- A nonzero section on a proper integral curve gives an effective Cartier ideal of inverse
class, and the degree of the line bundle is the length over the ground field of its zero
subscheme. -/
theorem exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ∧
        L.eulerDegree k = (I.subschemeι ≫ X ↘ Spec (.of k)).finrank default :=
  ⟨_, L.isEffectiveCartier_zeroIdealSheaf hs, L.mk_toInvertibleSheaf_zeroIdealSheaf hs,
    (L.isFinite_and_eulerDegree_eq_finrank_zeroIdealSheaf k hs).2⟩

/-- On a proper integral curve, a nonzero section of a line bundle `L` does not vanish at all of
more than `deg L` distinct points. -/
theorem exists_notMem_support_zeroIdealSheaf_of_eulerDegree_lt {ι : Type*} {x : ι → X}
    (hx : Function.Injective x) {s : Γ(L.obj, ⊤)} (hs : s ≠ 0)
    (h : L.eulerDegree k < Nat.card ι) : ∃ i, x i ∉ (L.zeroIdealSheaf s).support := by
  by_contra! hmem
  obtain ⟨hfin, hdegree⟩ := L.isFinite_and_eulerDegree_eq_finrank_zeroIdealSheaf k hs
  let Z := (L.zeroIdealSheaf s).subscheme
  have hrange (i : ι) : ∃ z : Z, (L.zeroIdealSheaf s).subschemeι z = x i := by
    rw [← Set.mem_range, Scheme.IdealSheafData.range_subschemeι]
    exact hmem i
  choose z hz using hrange
  have hzinj : Function.Injective z := fun i j hij ↦ hx (by rw [← hz i, ← hz j, hij])
  have : Finite Z := Set.finite_univ_iff.mp <|
    (((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of k)).finite_preimage_singleton
      default).subset fun z _ ↦ Subsingleton.elim _ _
  have hcard := (Nat.card_le_card_of_injective z hzinj).trans
    (Scheme.Hom.natCard_le_finrank_of_field
      ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of k)) default)
  rw [hdegree] at h
  exact absurd hcard (not_le_of_gt (by exact_mod_cast h))

/-- A line bundle with a nonzero global section on a proper integral curve has nonnegative
Euler-characteristic degree, even when the curve is singular. -/
theorem eulerDegree_nonneg_of_ne_zero (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    0 ≤ L.eulerDegree k := by
  obtain ⟨I, _, _, hdegree⟩ := L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero k s hs
  exact hdegree.symm ▸ Int.natCast_nonneg _

/-- On an integral proper curve, every morphism from a line bundle of higher degree to a line
bundle of lower degree is zero. -/
theorem subsingleton_hom_of_eulerDegree_lt {A B : InvertibleSheaf X}
    (h : B.eulerDegree k < A.eulerDegree k) : Subsingleton (A.obj ⟶ B.obj) := by
  let T := tensorProduct B A.dual
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    ((relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance)
  have hT : T.eulerDegree k < 0 := by
    simpa only [T, eulerDegree_tensorProduct, eulerDegree_dual, ← sub_eq_add_neg] using
      sub_neg.mpr h
  have hs : Subsingleton Γ(T.obj, ⊤) := (subsingleton_iff_forall_eq 0).mpr fun s ↦
    by_contradiction fun hs ↦ (not_le_of_gt hT) (T.eulerDegree_nonneg_of_ne_zero k s hs)
  exact (A.homEquivSectionsTensorProductDual B).subsingleton_congr.mpr hs

/-- A line bundle on a proper integral curve that has a nonzero global section has degree
zero exactly when it is trivial. No genus, smoothness, or rational-point assumption is needed. -/
theorem eulerDegree_eq_zero_iff_of_ne_zero (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    L.eulerDegree k = 0 ↔ LineBundleClass.mk L = 1 := by
  constructor
  · intro hdeg
    obtain ⟨I, hI, hclass, hdegree⟩ :=
      L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero k s hs
    have := hI.isFinite_subschemeι_comp (f := X ↘ Spec (.of k))
    rw [hdeg] at hdegree
    have hempty : IsEmpty I.subscheme := by
      have hnot := (Scheme.Hom.finrank_eq_zero_iff_notMem_range
        (I.subschemeι ≫ X ↘ Spec (.of k)) default).mp (Int.natCast_eq_zero.mp hdegree.symm)
      exact ⟨fun x ↦ hnot ⟨x, Subsingleton.elim _ _⟩⟩
    have htop := I.isEmpty_subscheme_iff_eq_top.mp hempty
    have hclassOne : LineBundleClass.mk hI.toInvertibleSheaf = 1 := by
      subst I
      exact LineBundleClass.mk_toInvertibleSheaf_top
    exact inv_eq_one.mp (hclass.symm.trans hclassOne)
  · intro hclass
    rw [← LineBundleClass.eulerDegree_mk, hclass, LineBundleClass.eulerDegree_one]

/-- On a proper integral curve a section of a line bundle of nonpositive degree
vanishes everywhere or nowhere. -/
theorem nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_nonpos
    (hd : L.eulerDegree k ≤ 0) (s : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus s = ⊥ ∨ L.obj.nonvanishingLocus s = ⊤ := by
  by_cases hs : s = 0
  · rw [hs, Scheme.Modules.nonvanishingLocus_zero]
    exact Or.inl rfl
  have he := hd.antisymm (L.eulerDegree_nonneg_of_ne_zero k s hs)
  exact nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one
    (isField_of_universallyClosed k (X ↘ Spec (.of k)))
    ((L.eulerDegree_eq_zero_iff_of_ne_zero k s hs).mp he) s

/-- Let `f : X ⟶ Y` be a morphism from a proper integral curve and `M` a line bundle on `Y` whose
pullback to `X` has nonpositive degree. The inverse image in `X` of the nonvanishing locus of a
global section of `M` is empty or all of `X`. -/
theorem preimage_nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_pullback_nonpos
    {Y : Scheme.{u}} (f : X ⟶ Y) (M : InvertibleSheaf Y)
    (hd : ((pullback f).obj M).eulerDegree k ≤ 0) (s : Γ(M.obj, ⊤)) :
    f ⁻¹ᵁ M.obj.nonvanishingLocus s = ⊥ ∨ f ⁻¹ᵁ M.obj.nonvanishingLocus s = ⊤ := by
  -- This is the argument for one curve in the proof of
  -- `InvertibleSheaf.nonvanishingLocus_eq_top_of_eulerDegree_pullback_nonpos`.
  rw [← f.nonvanishingLocus_pullbackSectionsLE_top (M := M.obj) s]
  -- `pullback_obj_obj` holds by `rfl`. Rewriting the module alone would leave the dependent
  -- section in the old module, so the definitional equality is used here.
  exact ((pullback f).obj M).nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_nonpos k hd
    (f.pullbackSectionsLE M.obj ⊤ ⊤ f.preimage_top.ge s)

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
