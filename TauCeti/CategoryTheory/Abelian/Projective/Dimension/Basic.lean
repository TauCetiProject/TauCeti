/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Comparing projective dimensions, and subobjects of projectives

The projective dimension of an object `Y` is at most that of an object `X`, possibly in a
different abelian category, exactly when every bound `HasProjectiveDimensionLT X n` implies the
same bound on `Y` (`CategoryTheory.projectiveDimension_le_projectiveDimension_iff`). This compares
projective dimensions degree by degree without unfolding their definition as an infimum.
`CategoryTheory.projectiveDimension_le_of_forall_lt` gives a bound from the strict bounds
in every natural degree above it. Equivalently, it suffices to bound the degrees of
nonzero extensions out of the object
(`CategoryTheory.projectiveDimension_le_of_forall_ext_ne_zero`).

A fully faithful exact functor preserving projectives, out of an abelian category with enough
projectives, preserves and reflects strict projective-dimension bounds
(`CategoryTheory.Functor.hasProjectiveDimensionLT_obj_iff`) and hence preserves projective
dimension (`CategoryTheory.Functor.projectiveDimension_obj`).

An exact functor out of an abelian category with enough projectives that sends projective objects
to objects of projective dimension at most `d` raises projective dimension by at most `d`
(`CategoryTheory.Functor.hasProjectiveDimensionLE_obj_add`).

In an abelian category with enough projectives, every object has projective dimension at most one
if and only if every subobject of a projective object is projective. This is the hereditary
condition, expressed using Mathlib's existing projective-dimension predicate.

A morphism `f` of projective objects shifts dimension by two between its kernel and its cokernel
(`CategoryTheory.hasProjectiveDimensionLT_cokernel_iff_kernel`).

A nonzero endomorphism `e` of a projective object `P` with `e ≫ e = 0`, exact in the middle of
`P ⟶ P ⟶ P`, has a cokernel of infinite projective dimension when `0` and `1` are the only
idempotents of `End P` (`CategoryTheory.not_hasProjectiveDimensionLT_cokernel_of_exact`).

If a morphism `g : X ⟶ Y` has projective kernel and projective target, and its cokernel has
projective dimension at most one, for instance in a hereditary abelian category, then `X` is
projective (`Quiver.Hom.projective_of_projective_kernel_of_hasProjectiveDimensionLE_one`).

The chosen projective presentation `0 ⟶ ker π ⟶ P ⟶ X ⟶ 0` of an object is short exact
(`CategoryTheory.Projective.kernelShortComplex_shortExact`), and `ker π` is projective when the
object has projective dimension at most one.

When coproducts indexed by `ι` are exact, for instance for direct sums of modules, a coproduct of
objects of projective dimension at most `n` has projective dimension at most `n`
(`CategoryTheory.hasProjectiveDimensionLT_of_isColimit_cofan`). The index type is arbitrary, so
this also covers countable direct sums in a category of modules in any universe.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 4.2 (hereditary rings).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

/-- Bound the projective dimension by checking every natural degree above the bound. -/
theorem projectiveDimension_le_of_forall_lt
    {X : C} {m : WithBot ℕ∞} (h : ∀ n : ℕ, m < n → HasProjectiveDimensionLT X n) :
    projectiveDimension X ≤ m := by
  unfold projectiveDimension
  exact sInf_le h

/-- The projective dimension of an object is bounded by any upper bound on the degrees
of its nonzero extensions, with arbitrary target. -/
theorem projectiveDimension_le_of_forall_ext_ne_zero [HasExt C] {X : C} {c : WithBot ℕ∞}
    (h : ∀ (m : ℕ) (Y : C) (x : Abelian.Ext X Y m), x ≠ 0 → (m : WithBot ℕ∞) ≤ c) :
    projectiveDimension X ≤ c := by
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ HasProjectiveDimensionLT.mk ?_
  intro m hm Y x
  by_contra hx
  exact hn.not_ge ((Nat.cast_le.mpr hm).trans (h m Y x hx))

/-- The projective dimension of `Y` is at most that of `X` exactly when every bound on the
projective dimension of `X` is also a bound for `Y`. The objects may lie in different abelian
categories. -/
theorem projectiveDimension_le_projectiveDimension_iff {D : Type*} [Category* D] [Abelian D]
    {X : C} {Y : D} :
    projectiveDimension Y ≤ projectiveDimension X ↔
      ∀ n : ℕ, HasProjectiveDimensionLT X n → HasProjectiveDimensionLT Y n :=
  ⟨fun h _ hX ↦ projectiveDimension_lt_iff.1 (h.trans_lt (projectiveDimension_lt_iff.2 hX)),
    fun h ↦ by
      unfold projectiveDimension
      refine sInf_le_sInf fun d hd ↦ ?_
      simp only [Set.mem_ofPred_eq] at hd ⊢
      exact fun i hi ↦ h i (hd i hi)⟩

/-- A fully faithful exact functor preserving projectives preserves and reflects strict
projective-dimension bounds if the source has enough projectives. -/
theorem Functor.hasProjectiveDimensionLT_obj_iff {D : Type*} [Category* D] [Abelian D]
    [EnoughProjectives C] (F : C ⥤ D) [F.Full] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.PreservesProjectiveObjects]
    (X : C) (n : ℕ) :
    HasProjectiveDimensionLT (F.obj X) n ↔ HasProjectiveDimensionLT X n := by
  cases n with
  | zero =>
    simp only [hasProjectiveDimensionLT_zero_iff_isZero]
    exact ⟨IsZero.of_full_of_faithful_of_isZero F X, F.map_isZero⟩
  | succ n =>
    let := F.additive_of_preserves_binary_products
    let := HasExt.standard C
    let := HasExt.standard D
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hasProjectiveDimensionLT_iff] at h ⊢
      intro i hi Y e
      exact (F.mapExt_bijective_of_preservesProjectiveObjects X Y i).injective
        ((h i hi (F.mapExtAddHom X Y i e)).trans (map_zero _).symm)
    · have hX := ObjectProperty.hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.2 h
      exact (ObjectProperty.hasFiniteResolutionOfLength.map_exactFunctor F
        (fun _ hP ↦ F.projective_obj_of_projective hP) X hX).hasProjectiveDimensionLE

/-- A fully faithful exact functor preserving projectives preserves projective dimension if the
source has enough projectives. -/
theorem Functor.projectiveDimension_obj {D : Type*} [Category* D] [Abelian D]
    [EnoughProjectives C] (F : C ⥤ D) [F.Full] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.PreservesProjectiveObjects]
    (X : C) : projectiveDimension (F.obj X) = projectiveDimension X :=
  le_antisymm
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (F.hasProjectiveDimensionLT_obj_iff X n).2)
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (F.hasProjectiveDimensionLT_obj_iff X n).1)

/-- If `g : X ⟶ Y` has projective kernel and projective target, and its cokernel has projective
dimension at most one (for instance in an abelian category of projective dimension at most one),
then `X` is projective. -/
theorem _root_.Quiver.Hom.projective_of_projective_kernel_of_hasProjectiveDimensionLE_one
    {X Y : C} (g : X ⟶ Y) [Projective (kernel g)] [Projective Y]
    [HasProjectiveDimensionLE (cokernel g) 1] : Projective X := by
  -- The image of `g` is a subobject of `Y` with quotient the cokernel of `g`, so it is projective,
  -- and `X` is an extension of it by `kernel g`.
  have : Projective (image g) := projective_iff_hasProjectiveDimensionLT_one.mpr
    ((ShortComplex.shortExact_image_ι_cokernel_π g).hasProjectiveDimensionLT_X₁ 1
      inferInstance inferInstance)
  have hS := ShortComplex.kernelSequence_exact g
  exact projective_iff_hasProjectiveDimensionLT_one.mpr
    (hS.shortExact_factorThruImage.hasProjectiveDimensionLT_X₂ 1
      (inferInstanceAs (HasProjectiveDimensionLT (kernel g) 1))
      (inferInstanceAs (HasProjectiveDimensionLT (image g) 1)))

/-- A subobject of a projective object is projective if its quotient has projective dimension
at most one. -/
theorem projective_of_mono_of_hasProjectiveDimensionLE_one {X Y : C} (f : X ⟶ Y)
    [Mono f] [Projective Y] [HasProjectiveDimensionLE (cokernel f) 1] : Projective X :=
  have : Projective (kernel f) := (isZero_kernel_of_mono f).projective
  f.projective_of_projective_kernel_of_hasProjectiveDimensionLE_one

/-- **Dimension shifting along a morphism of projectives.** For a morphism `f : P ⟶ Q` of
projective objects, the exact sequence `0 ⟶ ker f ⟶ P ⟶ Q ⟶ coker f ⟶ 0` lowers the projective
dimension of `coker f` by two: it is less than `n + 3` exactly when that of `ker f` is less than
`n + 1`. -/
theorem hasProjectiveDimensionLT_cokernel_iff_kernel {P Q : C} (f : P ⟶ Q) [Projective P]
    [Projective Q] (n : ℕ) :
    HasProjectiveDimensionLT (cokernel f) (n + 3) ↔
      HasProjectiveDimensionLT (kernel f) (n + 1) := by
  have hz : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    simp [← cancel_mono (Abelian.image.ι f)]
  have h₁ : (ShortComplex.mk _ _ hz).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _
        (isKernelOfComp (Abelian.image.ι f) f (kernelIsKernel f) hz (by simp)) }
  have h₂ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  exact (h₂.hasProjectiveDimensionLT_X₃_iff (n + 1) ‹_›).trans
    (h₁.hasProjectiveDimensionLT_X₃_iff n ‹_›)

/-- **A square-zero endomorphism with periodic resolution.** Let `e : P ⟶ P` be a nonzero
endomorphism of a projective object with `e ≫ e = 0`, exact in the middle of `P ⟶ P ⟶ P`, and
suppose that the only idempotents of `End P` are `0` and `1` (e.g. `End P` is local). Then
`coker e` has infinite projective dimension. -/
theorem not_hasProjectiveDimensionLT_cokernel_of_exact {P : C} [Projective P]
    (hP : ∀ q : End P, IsIdempotentElem q → q = 0 ∨ q = 1) {e : P ⟶ P} (he : e ≠ 0)
    (hee : e ≫ e = 0) (hS : (ShortComplex.mk e e hee).Exact) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (cokernel e) n := by
  intro hn
  let ι := Abelian.image.ι e
  let π := Abelian.factorThruImage e
  have hfac : π ≫ ι = e := Abelian.image.fac e
  have hιπ : ι ≫ π = 0 := by
    rw [← cancel_mono ι, Category.assoc, hfac, zero_comp, ← cancel_epi π, ← Category.assoc,
      hfac, hee, comp_zero]
  have hπ : e ≫ π = 0 := by rw [← cancel_mono ι, Category.assoc, hfac, hee, zero_comp]
  -- The image `I` of `e` sits in short exact sequences `0 ⟶ I ⟶ P ⟶ coker e ⟶ 0` and, by
  -- exactness, `0 ⟶ I ⟶ P ⟶ I ⟶ 0`.
  have h₁ : (ShortComplex.mk ι (cokernel.π e) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  let φ₁ : ShortComplex.mk e π hπ ⟶ ShortComplex.mk e e hee :=
    { τ₁ := 𝟙 P, τ₂ := 𝟙 P, τ₃ := ι, comm₂₃ := by simp [hfac] }
  let φ₂ : ShortComplex.mk e π hπ ⟶ ShortComplex.mk ι π hιπ :=
    { τ₁ := π, τ₂ := 𝟙 P, τ₃ := 𝟙 _, comm₁₂ := by simp [hfac] }
  have : Mono φ₁.τ₃ := inferInstanceAs (Mono ι)
  have : Epi φ₂.τ₁ := inferInstanceAs (Epi π)
  have h₂ : (ShortComplex.mk ι π hιπ).ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).1
        ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).2 hS) }
  -- So `I` is projective as soon as its projective dimension is finite, and a finite projective
  -- dimension of `coker e` makes that of `I` finite.
  have hI (m : ℕ) (hm : HasProjectiveDimensionLT (Abelian.image e) (m + 1)) :
      Projective (Abelian.image e) := by
    induction m with
    | zero => exact projective_iff_hasProjectiveDimensionLT_one.2 hm
    | succ m ih => exact ih ((h₂.hasProjectiveDimensionLT_X₃_iff m inferInstance).1 hm)
  have : HasProjectiveDimensionLT (cokernel e) (n + 2) :=
    hasProjectiveDimensionLT_of_ge _ n _ (by omega)
  have : Projective (Abelian.image e) :=
    hI n ((h₁.hasProjectiveDimensionLT_X₃_iff n inferInstance).1 this)
  -- Then `π` splits, and its idempotent `π ≫ s` of `End P` is `0` or `1`; either way `e = 0`.
  let s := Projective.factorThru (𝟙 _) π
  have hs : s ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  have hq : IsIdempotentElem (End.of (π ≫ s)) := End.ext (by
    simp only [End.mul_asHom, Category.assoc, reassoc_of% hs])
  refine he ?_
  rcases hP _ hq with h | h
  · -- `π = π ≫ s ≫ π = 0`.
    have h' : π ≫ s = 0 := congr($(h).asHom)
    rw [← hfac, ← Category.comp_id π, ← hs, ← Category.assoc, h', zero_comp, zero_comp]
  · -- `ι = ι ≫ π ≫ s = 0`.
    have h' : π ≫ s = 𝟙 P := congr($(h).asHom)
    rw [← hfac, ← Category.comp_id ι, ← h', ← Category.assoc ι, hιπ, zero_comp, comp_zero]

variable (C) [EnoughProjectives C]

variable {C} in
/-- The short complex `ker π ⟶ P ⟶ X` of the chosen projective presentation `π : P ⟶ X`. -/
noncomputable abbrev Projective.kernelShortComplex (X : C) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X) (kernel.condition _)

variable {C} in
/-- The chosen projective presentation `0 ⟶ ker π ⟶ P ⟶ X ⟶ 0` is short exact. -/
theorem Projective.kernelShortComplex_shortExact (X : C) :
    (Projective.kernelShortComplex X).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }

instance (X : C) : Projective (Projective.kernelShortComplex X).X₂ :=
  inferInstanceAs (Projective (Projective.over X))

/-- The kernel of the chosen projective cover of an object of projective dimension at most one is
projective. -/
instance (X : C) [HasProjectiveDimensionLE X 1] :
    Projective (Projective.kernelShortComplex X).X₁ :=
  projective_iff_hasProjectiveDimensionLT_one.2
    ((Projective.kernelShortComplex_shortExact X).hasProjectiveDimensionLT_X₁ 1 inferInstance ‹_›)

variable {C} in
/-- If an exact functor `F` sends every projective object to an object of projective dimension at
most `d`, and the source has enough projectives, then `F` sends objects of projective dimension at
most `n` to objects of projective dimension at most `n + d`. -/
theorem Functor.hasProjectiveDimensionLE_obj_add {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] {d : ℕ}
    (hF : ∀ (P : C) [Projective P], HasProjectiveDimensionLE (F.obj P) d)
    (n : ℕ) (X : C) [HasProjectiveDimensionLE X n] :
    HasProjectiveDimensionLE (F.obj X) (n + d) := by
  let := F.additive_of_preserves_binary_products
  induction n generalizing X with
  | zero =>
    have : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr ‹_›
    rw [zero_add]
    exact hF X
  | succ n ih =>
    -- Shift dimension along the image by `F` of the presentation `0 ⟶ ker π ⟶ P ⟶ X ⟶ 0`.
    have hS := Projective.kernelShortComplex_shortExact X
    have : HasProjectiveDimensionLE (Projective.kernelShortComplex X).X₁ n :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) inferInstance ‹_›
    have : HasProjectiveDimensionLT (F.obj (Projective.kernelShortComplex X).X₂) (d + 1) :=
      hF (Projective.kernelShortComplex X).X₂
    rw [Nat.add_right_comm n 1 d]
    exact (hS.map_of_exact F).hasProjectiveDimensionLT_X₃ (n + d + 1) (ih _)
      (hasProjectiveDimensionLT_of_ge
        (F.obj (Projective.kernelShortComplex X).X₂) (d + 1) (n + d + 2) (by lia))

/-- Every object has projective dimension at most one precisely when every monomorphism into a
projective object has projective source. -/
theorem forall_hasProjectiveDimensionLE_one_iff_projective_of_mono :
    (∀ X : C, HasProjectiveDimensionLE X 1) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f] [Projective Y], Projective X :=
  ⟨fun h _ _ f _ _ ↦ have := h (cokernel f); projective_of_mono_of_hasProjectiveDimensionLE_one f,
    fun h X ↦
      -- Name both instances, so that instance search does not try the local hypothesis `h`.
      have : Projective (Projective.over X) := Projective.projective_over X
      have : Projective (kernel (Projective.π X)) := h (kernel.ι _)
      (Projective.kernelShortComplex_shortExact X).hasProjectiveDimensionLT_X₃ 1
        inferInstance inferInstance⟩

section Coproducts

variable {C} {ι : Type*} [HasColimitsOfShape (Discrete ι) C]
  [HasExactColimitsOfShape (Discrete ι) C]

/-- When coproducts indexed by `ι` are exact, the point of a colimit cofan of objects of
projective dimension `< n` has projective dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_isColimit_cofan {X : ι → C} {c : Cofan X} (hc : IsColimit c)
    (n : ℕ) (h : ∀ i, HasProjectiveDimensionLT (X i) n) : HasProjectiveDimensionLT c.pt n := by
  induction n generalizing X c with
  | zero =>
    simp only [hasProjectiveDimensionLT_zero_iff_isZero] at h ⊢
    exact (IsZero.iff_id_eq_zero _).2 (Cofan.IsColimit.hom_ext hc _ _ fun i ↦ (h i).eq_of_src _ _)
  | succ n ih =>
    rcases n with _ | n
    · have (i : ι) : Projective (X i) := projective_iff_hasProjectiveDimensionLT_one.2 (h i)
      exact projective_iff_hasProjectiveDimensionLT_one.1 (Projective.of_isColimit_cofan hc)
    -- Cover every summand by a projective object; the kernels have projective dimension `< n + 1`.
    have hK (i : ι) := Projective.kernelShortComplex_shortExact (X i)
    let T : ShortComplex (Discrete ι ⥤ C) :=
      ShortComplex.mk (X₁ := Discrete.functor fun i ↦ kernel (Projective.π (X i)))
        (X₂ := Discrete.functor fun i ↦ Projective.over (X i)) (X₃ := Discrete.functor X)
        (Discrete.natTrans fun i ↦ kernel.ι (Projective.π (X i.as)))
        (Discrete.natTrans fun i ↦ Projective.π (X i.as)) (by ext; simp)
    have hT : T.ShortExact := ShortComplex.shortExact_of_forall_evaluation T fun i ↦ hK i.as
    -- Taking coproducts gives a short exact sequence `∐ ker ⟶ ∐ P ⟶ ∐ X`.
    have h₁ : HasProjectiveDimensionLT (colimit T.X₁) (n + 1) :=
      ih (colimit.isColimit _) fun i ↦
        (hK i).hasProjectiveDimensionLT_X₁ (n + 1) inferInstance (h i)
    have : Projective (colimit T.X₂) := Projective.of_isColimit_cofan (colimit.isColimit
      (Discrete.functor fun i ↦ Projective.over (X i)))
    have : HasProjectiveDimensionLT (colimit (Discrete.functor X)) (n + 2) :=
      (hT.map_of_exact colim).hasProjectiveDimensionLT_X₃ (n + 1) h₁
        (hasProjectiveDimensionLT_of_ge (colimit T.X₂) 1 _ (by lia))
    exact hasProjectiveDimensionLT_of_iso (colimit.isoColimitCocone ⟨c, hc⟩) _

/-- When coproducts indexed by `ι` are exact, a coproduct of objects of projective dimension
`< n` has projective dimension `< n`. -/
instance (X : ι → C) (n : ℕ) [∀ i, HasProjectiveDimensionLT (X i) n] :
    HasProjectiveDimensionLT (∐ X) n :=
  hasProjectiveDimensionLT_of_isColimit_cofan (coproductIsCoproduct X) n inferInstance

end Coproducts

end CategoryTheory
