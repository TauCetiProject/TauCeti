/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.HNFiltration
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import TauCeti.CategoryTheory.GrothendieckGroup.SubquotientPresentation

/-!
# Classes of Harder–Narasimhan factors in abelian `K₀`

The class in `TauCeti.AbelianK0 C` of an object `E` with a Harder–Narasimhan filtration is the sum
of the classes of the factors of the filtration. So an additive invariant of `E`, such as a rank or
a degree, is the sum of its values on the factors.

## Main results

* `CategoryTheory.Abelian.HNFiltration.abelianK0_of_chain_eq_sum_factor`: the class of a step
  of the filtration is the sum of the classes of the factors below it.
* `CategoryTheory.Abelian.HNFiltration.abelianK0_of_eq_sum_factor`: the class of `E` is the sum
  of the classes of the factors.
* `CategoryTheory.Abelian.HNFiltration.map_of_le_sum_of_mono`: upper bounds for an additive
  invariant on the subobjects of the factors add up to an upper bound on the subobjects of `E`. The
  case of a short exact sequence is `TauCeti.AbelianK0.map_of_le_add_of_mono`.
-/

public section

open CategoryTheory Limits TauCeti

universe w v u

namespace CategoryTheory.Abelian.HNFiltration

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C] {T : Type*} [LT T]
  {P : ObjectProperty C} {φ : C → T} {E : C}

/-- The class in abelian `K₀` of the step `Eᵢ` of a Harder–Narasimhan filtration is the sum of the
classes of the factors `Eⱼ₊₁ / Eⱼ` with `j < i`. This holds beyond the number of factors as well,
since the remaining factors `⊤ / ⊤` are zero. -/
theorem abelianK0_of_chain_eq_sum_factor (F : HNFiltration P φ E) (i : ℕ) :
    (AbelianK0.of (F.chain i : C) : AbelianK0.{w} C) =
      ∑ j ∈ Finset.range i, AbelianK0.of (F.factor j) := by
  have h0 : IsZero (F.chain 0 : C) := by
    rw [F.chain_zero]
    exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
  rw [AbelianK0.sum_range_of_cokernel_ofLE F.monotone_chain, AbelianK0.of_eq_zero_of_isZero h0,
    sub_zero]

/-- The class in abelian `K₀` of an object with a Harder–Narasimhan filtration is the sum of the
classes of the factors of the filtration. -/
theorem abelianK0_of_eq_sum_factor (F : HNFiltration P φ E) :
    (AbelianK0.of E : AbelianK0.{w} C) = ∑ i ∈ Finset.range F.n, AbelianK0.of (F.factor i) := by
  have : IsIso (F.chain F.n).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (F.chain_eq_top _ le_rfl)
  rw [← AbelianK0.of_congr (asIso (F.chain F.n).arrow), abelianK0_of_chain_eq_sum_factor]

section Ordered

variable {A : Type*} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]

/-- Let `l` be an additive invariant on abelian `K₀` with values in an ordered group. In a short
exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if `l` is at most `a` on the subobjects of `X₁` and at most
`b` on those of `X₃`, it is at most `a + b` on those of `X₂`: a subobject `G` of `X₂` is an
extension of its image in `X₃` by `G ∩ X₁`. -/
theorem _root_.TauCeti.AbelianK0.map_of_le_add_of_mono (l : AbelianK0.{w} C →+ A)
    {S : ShortComplex C} (hS : S.ShortExact) {a b : A}
    (ha : ∀ ⦃G : C⦄ (f : G ⟶ S.X₁) [Mono f], l (.of G) ≤ a)
    (hb : ∀ ⦃G : C⦄ (f : G ⟶ S.X₃) [Mono f], l (.of G) ≤ b) {G : C} (f : G ⟶ S.X₂) [Mono f] :
    l (.of G) ≤ a + b := by
  have := hS.mono_f
  let i : kernel (f ≫ S.g) ⟶ S.X₁ := hS.exact.lift (kernel.ι (f ≫ S.g) ≫ f) (by simp)
  have : Mono i := mono_of_mono_fac (hS.exact.lift_f _ _)
  rw [AbelianK0.of_eq_of_kernel_add_of_coimage (f ≫ S.g),
    AbelianK0.of_congr (Abelian.coimageIsoImage (f ≫ S.g)), map_add]
  exact add_le_add (ha i) (hb (Abelian.image.ι (f ≫ S.g)))

/-- Let `l` be an additive invariant on abelian `K₀` with values in an ordered group, and `E` an
object with a Harder–Narasimhan filtration. If `l` is at most `b i` on the subobjects of the `i`-th
factor, it is at most the sum of the `b i` on the subobjects of `E`. -/
theorem map_of_le_sum_of_mono (F : HNFiltration P φ E) (l : AbelianK0.{w} C →+ A) {b : ℕ → A}
    (h : ∀ i < F.n, ∀ ⦃G : C⦄ (f : G ⟶ F.factor i) [Mono f], l (.of G) ≤ b i) {G : C}
    (f : G ⟶ E) [Mono f] : l (.of G) ≤ ∑ i ∈ Finset.range F.n, b i := by
  have key (k : ℕ) (hk : k ≤ F.n) : ∀ ⦃G : C⦄ (f : G ⟶ (F.chain k : C)) [Mono f],
      l (.of G) ≤ ∑ i ∈ Finset.range k, b i := by
    induction k with
    | zero =>
      intro G f _
      have h0 : IsZero (F.chain 0 : C) := by
        rw [F.chain_zero]
        exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
      rw [AbelianK0.of_eq_zero_of_isZero (h0.of_mono f), map_zero, Finset.sum_range_zero]
    | succ k ih =>
      intro G f _
      rw [Finset.sum_range_succ]
      exact AbelianK0.map_of_le_add_of_mono l ((ExactStructure.abelian_conflation _).1
        (ExactStructure.abelian_conflation_of_mono
          (Subobject.ofLE _ _ (F.monotone_chain k.le_succ)))) (ih (by omega)) (h k (by omega)) f
  have : IsIso (F.chain F.n).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (F.chain_eq_top _ le_rfl)
  exact key F.n le_rfl (f ≫ inv (F.chain F.n).arrow)

end Ordered

end CategoryTheory.Abelian.HNFiltration
