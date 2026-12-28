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

end CategoryTheory.Abelian.HNFiltration
