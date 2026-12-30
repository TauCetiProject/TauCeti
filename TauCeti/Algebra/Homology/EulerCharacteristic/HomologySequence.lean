/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian

import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Homology.ShortComplex.Abelian
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Additivity of the alternating homology class on short exact sequences of complexes

Let `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` be a short exact sequence of cochain complexes in an abelian category
`C`, and let `v : C → G` be a function into an abelian group which is additive on the short exact
sequences of a class `P` of objects closed under kernels, such as a Serre class. If the homology
objects of the three complexes lie in `P` and vanish outside finite sets of degrees, then

```text
∑ n, (-1)ⁿ v (Hⁿ K₂) = ∑ n, (-1)ⁿ v (Hⁿ K₁) + ∑ n, (-1)ⁿ v (Hⁿ K₃)
```

(`CategoryTheory.ShortComplex.ShortExact.sum_negOnePow_smul_homology_X₂`). The terms of the
complexes are not required to lie in `P`, only their homology: this is the form needed when the
homology is supported on a closed subset while the terms are not.

The identity follows from the long exact homology sequence, all of whose terms lie in `P`, and holds
for every long exact sequence in `P`
(`CategoryTheory.ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_X₂_of_exact`). At each of its terms,
`CategoryTheory.ShortComplex.Exact.additive_X₂_eq_image_add_image` expresses the value of `v` as the
sum of the values on the images of the incoming and of the outgoing map; summing with alternating
signs, the images cancel in pairs. The same holds for the long exact cohomology sequence of a
homological functor on a distinguished triangle
(`CategoryTheory.ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_shift_obj_of_distTriang`).

In abelian `K₀` of the full subcategory of `P`, the identity reads
`∑ n, (-1)ⁿ [Hⁿ K₂] = ∑ n, (-1)ⁿ [Hⁿ K₁] + ∑ n, (-1)ⁿ [Hⁿ K₃]`
(`TauCeti.AbelianK0.sum_negOnePow_of_homology_of_shortExact`). It does not follow from the same
identity in `K₀(C)`, since `K₀` of a subcategory need not inject into `K₀(C)`.

## Main results

* `CategoryTheory.ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_X₂_of_exact`: additivity along a
  long exact sequence.
* `CategoryTheory.ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_shift_obj_of_distTriang`:
  additivity of the alternating sum of the values on the cohomology of a homological functor along a
  distinguished triangle.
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

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}
  [P.IsClosedUnderKernels] {G : Type*} [AddCommGroup G] {v : C → G}

/-- **Alternating sums of an additive function along a long exact sequence.** Let
`⋯ ⟶ X₁ n ⟶ X₂ n ⟶ X₃ n ⟶ X₁ (n + 1) ⟶ ⋯` be a long exact sequence whose terms lie in a class `P`
closed under kernels, and let `v` be a function additive on short exact sequences in `P`. Then the
alternating sum of the values of `v` on the objects `X₂ n` is the sum of those on the `X₁ n` and on
the `X₃ n`. Each sum runs over any finite set of degrees outside which the corresponding objects
vanish. -/
theorem ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_X₂_of_exact (hv : P.IsAdditiveOn v)
    {X₁ X₂ X₃ : ℤ → C} {f : ∀ n, X₁ n ⟶ X₂ n} {g : ∀ n, X₂ n ⟶ X₃ n}
    {δ : ∀ n, X₃ n ⟶ X₁ (n + 1)} {hfg : ∀ n, f n ≫ g n = 0} {hgδ : ∀ n, g n ≫ δ n = 0}
    {hδf : ∀ n, δ n ≫ f (n + 1) = 0} (he₂ : ∀ n, (ShortComplex.mk _ _ (hfg n)).Exact)
    (he₃ : ∀ n, (ShortComplex.mk _ _ (hgδ n)).Exact)
    (he₁ : ∀ n, (ShortComplex.mk _ _ (hδf n)).Exact)
    (h₁ : ∀ n, P (X₁ n)) (h₂ : ∀ n, P (X₂ n)) (h₃ : ∀ n, P (X₃ n)) {s₁ s₂ s₃ : Finset ℤ}
    (hs₁ : ∀ n ∉ s₁, IsZero (X₁ n)) (hs₂ : ∀ n ∉ s₂, IsZero (X₂ n))
    (hs₃ : ∀ n ∉ s₃, IsZero (X₃ n)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • v (X₂ n) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • v (X₁ n) + ∑ n ∈ s₃, (n.negOnePow : ℤ) • v (X₃ n) := by
  -- `P` contains the kernel of an identity, a zero object
  have : P.ContainsZero :=
    ⟨_, isZero_kernel_of_mono (𝟙 (X₁ 0)), P.prop_kernel _ (h₁ 0) (h₁ 0)⟩
  -- by exactness, the image of each map is the kernel of the next one, so it lies in `P`
  have hP {S : ShortComplex C} (hS : S.Exact) (h₂ : P S.X₂) (h₃ : P S.X₃) :
      P (Abelian.image S.f) :=
    (P.prop_of_isLimit_kernelFork hS.isLimitImage h₂ h₃ :)
  have hPf (n : ℤ) := hP (he₂ n) (h₂ n) (h₃ n)
  have hPg (n : ℤ) := hP (he₃ n) (h₃ n) (h₁ (n + 1))
  have hPδ (n : ℤ) := hP (he₁ n) (h₁ (n + 1)) (h₂ (n + 1))
  -- the values of `v` on these images
  set a : ℤ → G := fun n ↦ v (Abelian.image (δ n))
  set b : ℤ → G := fun n ↦ v (Abelian.image (f n))
  set c : ℤ → G := fun n ↦ v (Abelian.image (g n))
  have hA (n : ℤ) : v (X₂ n) = b n + c n :=
    (he₂ n).additive_X₂_eq_image_add_image hv (hPf n) (h₂ n) (hPg n)
  have hB (n : ℤ) : v (X₃ n) = c n + a n :=
    (he₃ n).additive_X₂_eq_image_add_image hv (hPg n) (h₃ n) (hPδ n)
  have hC (n : ℤ) : v (X₁ (n + 1)) = a n + b (n + 1) :=
    (he₁ n).additive_X₂_eq_image_add_image hv (hPδ n) (h₁ (n + 1)) (hPf (n + 1))
  -- each of these images vanishes outside a finite set of degrees
  have ha : ∀ n ∉ s₃, a n = 0 := fun n hn ↦
    hv.eq_zero_of_isZero (IsZero.of_epi (Abelian.factorThruImage _) (hs₃ n hn))
  have hb : ∀ n ∉ s₁, b n = 0 := fun n hn ↦
    hv.eq_zero_of_isZero (IsZero.of_epi (Abelian.factorThruImage _) (hs₁ n hn))
  have hc : ∀ n ∉ s₂, c n = 0 := fun n hn ↦
    hv.eq_zero_of_isZero (IsZero.of_epi (Abelian.factorThruImage _) (hs₂ n hn))
  -- so the families of their values, with alternating signs, have finite support
  have hfin {f : ℤ → G} {s : Finset ℤ} (hf : ∀ n ∉ s, f n = 0) : Function.HasFiniteSupport f :=
    s.finite_toSet.subset (Function.support_subset_iff'.2 hf)
  have hsmul {f : ℤ → G} (hf : Function.HasFiniteSupport f) :
      Function.HasFiniteSupport fun n : ℤ ↦ (n.negOnePow : ℤ) • f n :=
    .fun_smul_right _ hf
  have hfa := hsmul (hfin ha)
  have hfb := hsmul (hfin hb)
  have hfc := hsmul (hfin hc)
  have hfb₁ : Function.HasFiniteSupport fun n : ℤ ↦ (n.negOnePow : ℤ) • b (n + 1) :=
    hsmul (f := b ∘ (· + 1)) ((hfin hb).comp_of_injective (add_left_injective 1))
  simp only [← finiteEulerSum_def]
  rw [finiteEulerSum_eq_finsum _ fun n hn ↦ hv.eq_zero_of_isZero (hs₁ n hn),
    finiteEulerSum_eq_finsum _ fun n hn ↦ hv.eq_zero_of_isZero (hs₂ n hn),
    finiteEulerSum_eq_finsum _ fun n hn ↦ hv.eq_zero_of_isZero (hs₃ n hn),
    ← neg_eq_iff_eq_neg.2 (finsum_negOnePow_smul_add_one fun n ↦ v (X₁ n))]
  simp only [hA, hB, hC, smul_add]
  rw [finsum_add_distrib hfb hfc, finsum_add_distrib hfc hfa, finsum_add_distrib hfa hfb₁,
    finsum_negOnePow_smul_add_one b]
  abel

/-- **Alternating sums of an additive function along the cohomology of a distinguished triangle.**
Let `F` be a homological functor with a shift sequence, `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` a distinguished triangle
whose vertices have cohomology in a class `P` closed under kernels, and `v` a function additive on
short exact sequences in `P`. For finite sets `s₁`, `s₂`, `s₃` of degrees outside which the
cohomology of `X`, `Y` and `Z` vanishes,
`∑ n ∈ s₂, (-1)ⁿ v (Fⁿ Y) = ∑ n ∈ s₁, (-1)ⁿ v (Fⁿ X) + ∑ n ∈ s₃, (-1)ⁿ v (Fⁿ Z)`. -/
theorem ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_shift_obj_of_distTriang
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : D ⥤ C) [F.ShiftSequence ℤ]
    [F.IsHomological] (hv : P.IsAdditiveOn v) {T : Triangle D} (hT : T ∈ distTriang D)
    (hP₁ : ∀ n, P ((F.shift n).obj T.obj₁)) (hP₂ : ∀ n, P ((F.shift n).obj T.obj₂))
    (hP₃ : ∀ n, P ((F.shift n).obj T.obj₃)) {s₁ s₂ s₃ : Finset ℤ}
    (h₁ : ∀ n ∉ s₁, IsZero ((F.shift n).obj T.obj₁))
    (h₂ : ∀ n ∉ s₂, IsZero ((F.shift n).obj T.obj₂))
    (h₃ : ∀ n ∉ s₃, IsZero ((F.shift n).obj T.obj₃)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • v ((F.shift n).obj T.obj₂) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • v ((F.shift n).obj T.obj₁) +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • v ((F.shift n).obj T.obj₃) :=
  hv.sum_negOnePow_smul_X₂_of_exact (F.homologySequence_exact₂ T hT)
    (fun n ↦ F.homologySequence_exact₃ T hT n (n + 1) rfl)
    (fun n ↦ F.homologySequence_exact₁ T hT n (n + 1) rfl) hP₁ hP₂ hP₃ h₁ h₂ h₃

namespace ShortComplex.ShortExact

variable {S : ShortComplex (CochainComplex C ℤ)}

/-- **The alternating homology class is additive on short exact sequences of complexes.** For a
short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of cochain complexes whose homology objects lie in a
class `P` closed under kernels, and for a function `v` additive on short exact sequences in `P`, the
alternating sum of the values of `v` on the homology of `K₂` is the sum of those of `K₁` and `K₃`.
Each sum runs over any finite set of degrees outside which the corresponding homology vanishes. -/
theorem sum_negOnePow_smul_homology_X₂ (hS : S.ShortExact) (hv : P.IsAdditiveOn v)
    (h₁ : ∀ n, P (S.X₁.homology n)) (h₂ : ∀ n, P (S.X₂.homology n))
    (h₃ : ∀ n, P (S.X₃.homology n)) {s₁ s₂ s₃ : Finset ℤ}
    (hs₁ : ∀ n ∉ s₁, IsZero (S.X₁.homology n)) (hs₂ : ∀ n ∉ s₂, IsZero (S.X₂.homology n))
    (hs₃ : ∀ n ∉ s₃, IsZero (S.X₃.homology n)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • v (S.X₂.homology n) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • v (S.X₁.homology n) +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • v (S.X₃.homology n) :=
  hv.sum_negOnePow_smul_X₂_of_exact hS.homology_exact₂
    (fun n ↦ hS.homology_exact₃ n (n + 1) rfl) (fun n ↦ hS.homology_exact₁ n (n + 1) rfl)
    h₁ h₂ h₃ hs₁ hs₂ hs₃

end ShortComplex.ShortExact

end CategoryTheory

namespace TauCeti.AbelianK0

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C} [P.ContainsZero]
  [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
  [EssentiallySmall.{w} P.FullSubcategory]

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
  obtain ⟨v, hv, hvP⟩ := exists_isAdditiveOn_of.{w} P
  simp only [← hvP]
  exact hS.sum_negOnePow_smul_homology_X₂ hv h₁ h₂ h₃ hs₁ hs₂ hs₃

end TauCeti.AbelianK0
