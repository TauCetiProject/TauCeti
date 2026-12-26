/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.Abelian
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Additivity of the alternating homology class on short exact sequences of complexes

Let `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` be a short exact sequence of cochain complexes in an abelian category
`C`, and let `v : C → G` be a function into an abelian group which is additive on the short exact
sequences of a class `P` of objects closed under kernels and cokernels, such as a Serre class. If
the homology objects of the three complexes lie in `P` and vanish outside finite sets of degrees,
then

```text
∑ n, (-1)ⁿ v (Hⁿ K₂) = ∑ n, (-1)ⁿ v (Hⁿ K₁) + ∑ n, (-1)ⁿ v (Hⁿ K₃)
```

(`CategoryTheory.ShortComplex.ShortExact.sum_negOnePow_smul_homology_X₂`). The terms of the
complexes are not required to lie in `P`, only their homology: this is the form needed when the
homology is supported on a closed subset while the terms are not.

The identity follows from the long exact homology sequence, all of whose terms lie in `P`. At each
of its terms, exactness and the rank--nullity identity
`CategoryTheory.ShortComplex.additive_X₂_eq_homology_add_image_add_image` express the value of `v`
as the sum of the values on the images of the incoming and of the outgoing map; summing with
alternating signs, the images cancel in pairs.

In abelian `K₀` of the full subcategory of `P`, the identity reads
`∑ n, (-1)ⁿ [Hⁿ K₂] = ∑ n, (-1)ⁿ [Hⁿ K₁] + ∑ n, (-1)ⁿ [Hⁿ K₃]`
(`TauCeti.AbelianK0.sum_negOnePow_of_homology_of_shortExact`). It does not follow from the same
identity in `K₀(C)`, since `K₀` of a subcategory need not inject into `K₀(C)`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.sum_negOnePow_smul_homology_X₂`: additivity for a
  function additive on short exact sequences in `P`.
* `TauCeti.AbelianK0.sum_negOnePow_of_homology_of_shortExact`: additivity in abelian `K₀` of the
  full subcategory of `P`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Theorem 1.3.1, for the long exact
  homology sequence.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 6,
  for the alternating homology class of a complex in `K₀`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
  [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] {G : Type*} [AddCommGroup G] {v : C → G}

/-- On an exact short complex in `P`, `v` takes on the middle term the sum of its values on the
images of the two maps. -/
private lemma additive_X₂_of_exact [P.ContainsZero] (hv : P.IsAdditiveOn v) {T : ShortComplex C}
    (hT : T.Exact)
    (h₁ : P T.X₁) (h₂ : P T.X₂) (h₃ : P T.X₃) :
    v T.X₂ = v (Abelian.image T.f) + v (Abelian.image T.g) := by
  rw [T.additive_X₂_eq_homology_add_image_add_image P v hv h₁ h₂ h₃,
    hv.eq_zero_of_isZero (T.exact_iff_isZero_homology.mp hT), zero_add]

omit [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] in
/-- An alternating sum over a finite set outside which the summands vanish is the alternating
`finsum`. -/
private lemma sum_eq_finsum (f : ℤ → G) {s : Finset ℤ} (hs : ∀ n ∉ s, f n = 0) :
    ∑ n ∈ s, (n.negOnePow : ℤ) • f n = ∑ᶠ n, (n.negOnePow : ℤ) • f n :=
  (finsum_eq_sum_of_support_subset _ fun n hn ↦ by_contra fun h ↦
    hn (by simp [hs n h])).symm

omit [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] in
/-- A function vanishing outside a finite set has an alternating sum of finite support. -/
private lemma hasFiniteSupport_negOnePow_smul (f : ℤ → G) {s : Finset ℤ}
    (hs : ∀ n ∉ s, f n = 0) :
    Function.HasFiniteSupport fun n : ℤ ↦ (n.negOnePow : ℤ) • f n :=
  s.finite_toSet.subset fun n hn ↦ by_contra fun h ↦ hn (by simp [hs n h])

omit [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] in
/-- Shifting the index of an alternating `finsum` by one changes its sign. -/
private lemma finsum_negOnePow_smul_eq_neg (f : ℤ → G) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • f n = -∑ᶠ n : ℤ, (n.negOnePow : ℤ) • f (n + 1) := by
  rw [← finsum_neg_distrib, ← finsum_comp_equiv (Equiv.addRight (1 : ℤ))
    (f := fun n : ℤ ↦ (n.negOnePow : ℤ) • f n)]
  refine finsum_congr fun n ↦ ?_
  simp [Int.negOnePow_succ]

variable {S : ShortComplex (CochainComplex C ℤ)}

/-- **The alternating homology class is additive on short exact sequences of complexes.** For a
short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of cochain complexes whose homology objects lie in a
class `P` closed under kernels and cokernels, and for a function `v` additive on short exact
sequences in `P`, the alternating sum of the values of `v` on the homology of `K₂` is the sum of
those of `K₁` and `K₃`. Each sum runs over any finite set of degrees outside which the
corresponding homology vanishes. -/
theorem sum_negOnePow_smul_homology_X₂ (hS : S.ShortExact) (hv : P.IsAdditiveOn v)
    (h₁ : ∀ n, P (S.X₁.homology n)) (h₂ : ∀ n, P (S.X₂.homology n))
    (h₃ : ∀ n, P (S.X₃.homology n)) {s₁ s₂ s₃ : Finset ℤ}
    (hs₁ : ∀ n ∉ s₁, IsZero (S.X₁.homology n)) (hs₂ : ∀ n ∉ s₂, IsZero (S.X₂.homology n))
    (hs₃ : ∀ n ∉ s₃, IsZero (S.X₃.homology n)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • v (S.X₂.homology n) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • v (S.X₁.homology n) +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • v (S.X₃.homology n) := by
  -- `P` contains the kernel of an identity, a zero object
  have : P.ContainsZero :=
    ⟨_, isZero_kernel_of_mono (𝟙 (S.X₁.homology 0)), P.prop_kernel _ (h₁ 0) (h₁ 0)⟩
  -- the values of `v` on the images of the three kinds of maps in the long exact sequence
  set a : ℤ → G := fun n ↦ v (Abelian.image (hS.δ n (n + 1) rfl))
  set b : ℤ → G := fun n ↦ v (Abelian.image (HomologicalComplex.homologyMap S.f n))
  set c : ℤ → G := fun n ↦ v (Abelian.image (HomologicalComplex.homologyMap S.g n))
  have hA (n : ℤ) : v (S.X₂.homology n) = b n + c n :=
    additive_X₂_of_exact P hv (hS.homology_exact₂ n) (h₁ n) (h₂ n) (h₃ n)
  have hB (n : ℤ) : v (S.X₃.homology n) = c n + a n :=
    additive_X₂_of_exact P hv (hS.homology_exact₃ n (n + 1) rfl) (h₂ n) (h₃ n) (h₁ (n + 1))
  have hC (n : ℤ) : v (S.X₁.homology (n + 1)) = a n + b (n + 1) :=
    additive_X₂_of_exact P hv (hS.homology_exact₁ n (n + 1) rfl) (h₃ n) (h₁ (n + 1))
      (h₂ (n + 1))
  -- each of these images vanishes outside a finite set of degrees
  have ha : ∀ n ∉ s₃, a n = 0 := fun n hn ↦
    hv.eq_zero_of_isZero (IsZero.of_epi (Abelian.factorThruImage _) (hs₃ n hn))
  have hb : ∀ n ∉ s₁, b n = 0 := fun n hn ↦
    hv.eq_zero_of_isZero (IsZero.of_epi (Abelian.factorThruImage _) (hs₁ n hn))
  have hc : ∀ n ∉ s₂, c n = 0 := fun n hn ↦
    hv.eq_zero_of_isZero (IsZero.of_epi (Abelian.factorThruImage _) (hs₂ n hn))
  have hfa := hasFiniteSupport_negOnePow_smul a ha
  have hfb := hasFiniteSupport_negOnePow_smul b hb
  have hfc := hasFiniteSupport_negOnePow_smul c hc
  have hfb₁ := hasFiniteSupport_negOnePow_smul (fun n ↦ b (n + 1))
    (s := s₁.image (· - 1)) fun n hn ↦ hb (n + 1) fun h ↦ hn (Finset.mem_image.mpr
      ⟨n + 1, h, add_sub_cancel_right n 1⟩)
  rw [sum_eq_finsum _ fun n hn ↦ hv.eq_zero_of_isZero (hs₁ n hn),
    sum_eq_finsum _ fun n hn ↦ hv.eq_zero_of_isZero (hs₂ n hn),
    sum_eq_finsum _ fun n hn ↦ hv.eq_zero_of_isZero (hs₃ n hn),
    finsum_negOnePow_smul_eq_neg fun n ↦ v (S.X₁.homology n)]
  simp only [hA, hB, hC, smul_add]
  rw [finsum_add_distrib hfb hfc, finsum_add_distrib hfc hfa, finsum_add_distrib hfa hfb₁,
    finsum_negOnePow_smul_eq_neg b]
  abel

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti.AbelianK0

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C} [P.ContainsZero]
  [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
  [EssentiallySmall.{w} P.FullSubcategory]

open Classical in
/-- The class in `K₀` of the full subcategory of `P` of an object of `C`, extended by zero to the
objects outside `P`. Only its values on objects of `P` are used. -/
private noncomputable def extend (X : C) : AbelianK0 P.FullSubcategory :=
  if h : P X then of ⟨X, h⟩ else 0

private lemma extend_of {X : C} (h : P X) :
    extend X = (of ⟨X, h⟩ : AbelianK0 P.FullSubcategory) := by
  simp [extend, h]

/-- The extended class is additive on the short exact sequences of `C` whose terms lie in `P`: they
are short exact in the full subcategory, as its inclusion is faithful and preserves zero
morphisms. -/
private lemma isAdditiveOn_extend : P.IsAdditiveOn (extend (P := P)) :=
  (P.isAdditiveOn_iff _).2 fun S hS h₁ h₂ h₃ ↦ by
    rw [extend_of h₁, extend_of h₂, extend_of h₃]
    let S' : ShortComplex P.FullSubcategory := ShortComplex.mk
      (ObjectProperty.homMk S.f : (⟨S.X₁, h₁⟩ : P.FullSubcategory) ⟶ ⟨S.X₂, h₂⟩)
      (ObjectProperty.homMk S.g : (⟨S.X₂, h₂⟩ : P.FullSubcategory) ⟶ ⟨S.X₃, h₃⟩)
      (by ext; exact S.zero)
    exact of_shortExact (S := S') (ShortExact.reflects_shortExact_of_faithful P.ι hS)

variable {S : ShortComplex (CochainComplex C ℤ)}

/-- **The alternating homology class in `K₀` of a subcategory is additive on short exact sequences
of complexes.** For a short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of cochain complexes in `C`
whose homology objects lie in a class `P` containing zero and closed under kernels, cokernels and
finite products, the identity
`∑ n, (-1)ⁿ [Hⁿ K₂] = ∑ n, (-1)ⁿ [Hⁿ K₁] + ∑ n, (-1)ⁿ [Hⁿ K₃]`
holds in abelian `K₀` of the full subcategory of `P`. Each sum runs over any finite set of degrees
outside which the corresponding homology vanishes. -/
theorem sum_negOnePow_of_homology_of_shortExact (hS : S.ShortExact)
    (h₁ : ∀ n, P (S.X₁.homology n)) (h₂ : ∀ n, P (S.X₂.homology n))
    (h₃ : ∀ n, P (S.X₃.homology n)) {s₁ s₂ s₃ : Finset ℤ}
    (hs₁ : ∀ n ∉ s₁, IsZero (S.X₁.homology n)) (hs₂ : ∀ n ∉ s₂, IsZero (S.X₂.homology n))
    (hs₃ : ∀ n ∉ s₃, IsZero (S.X₃.homology n)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • (of ⟨S.X₂.homology n, h₂ n⟩ : AbelianK0 P.FullSubcategory) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • of ⟨S.X₁.homology n, h₁ n⟩ +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • of ⟨S.X₃.homology n, h₃ n⟩ := by
  simp only [← extend_of]
  exact hS.sum_negOnePow_smul_homology_X₂ P isAdditiveOn_extend h₁ h₂ h₃ hs₁ hs₂ hs₃

end TauCeti.AbelianK0
