/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Module

/-!
# Gluing classes of the cohomology ring over an open cover

Let `k` be a commutative ring and `X` a space, with cohomology ring `H*(X; k) = ⨁ n, Hⁿ(X; k)`,
and let `U` and `V` be open sets covering `X`. This file proves that classes `a` of `U` and `b` of
`V` agreeing on `U ∩ V` are the restrictions of one class of `X`. This is the exactness of the
Mayer–Vietoris sequence at `Hⁿ(U) × Hⁿ(V)`
(`TopCat.exact_singularCohomologyMayerVietorisToProd_fromProd`), applied in every degree and
summed over the finitely many degrees in which `a` or `b` is nonzero.

## Main results

* `TopCat.exists_singularCohomologyAlgHom_subtypeVal_eq`: classes of two open sets covering `X`
  that agree on their intersection glue to a class of `X`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the Mayer–Vietoris sequence in cohomology).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Set

namespace TopCat

variable {k : Type w} [CommRing k] {X : TopCat.{w}}

/-- **Gluing classes over an open cover.** If `U` and `V` are open sets covering `X`, then classes
`a` of `U` and `b` of `V` whose restrictions to `U ∩ V` agree are the restrictions of one class `y`
of `X`. This is the exactness of the Mayer–Vietoris sequence at `Hⁿ(U) × Hⁿ(V)`
(`TopCat.exact_singularCohomologyMayerVietorisToProd_fromProd`), applied in every degree. -/
theorem exists_singularCohomologyAlgHom_subtypeVal_eq {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ)
    {a : ⨁ n, ((of U).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)}
    {b : ⨁ n, ((of V).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)}
    (hab : singularCohomologyAlgHom (ofHom (ContinuousMap.inclusion inter_subset_left)) a =
      singularCohomologyAlgHom (ofHom (ContinuousMap.inclusion inter_subset_right)) b) :
    ∃ y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w),
      singularCohomologyAlgHom (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) y = a ∧
        singularCohomologyAlgHom (ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩) y = b := by
  classical
  -- In each degree, the components of `a` and `b` glue by Mayer–Vietoris.
  have h (n : ℕ) : ∃ y : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n,
      TopCat.singularCohomologyMap (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) n y = a n ∧
        TopCat.singularCohomologyMap (ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩) n y = b n := by
    have hn := congrArg (fun x ↦ x n) hab
    simp only [singularCohomologyAlgHom_apply] at hn
    obtain ⟨y, hy⟩ := (exact_singularCohomologyMayerVietorisToProd_fromProd _ k _ hU hV hUV n
      (a n, b n)).1 (by rw [singularCohomologyMayerVietorisFromProd_apply, hn, sub_self])
    rw [singularCohomologyMayerVietorisToProd_apply, Prod.ext_iff] at hy
    exact ⟨y, hy⟩
  choose y hy using h
  -- Sum the glued components over the degrees in which `a` or `b` is nonzero.
  have hsum {Z : Set X} (c : ⨁ n, ((of Z).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) n : Type w)) {S : Finset ℕ} (hS : DFinsupp.support c ⊆ S)
      (hc : ∀ n, TopCat.singularCohomologyMap (ofHom ⟨((↑) : Z → X), continuous_subtypeVal⟩) n
        (y n) = c n) :
      singularCohomologyAlgHom (ofHom ⟨((↑) : Z → X), continuous_subtypeVal⟩)
        (∑ n ∈ S, DirectSum.of _ n (y n)) = c := by
    simp only [map_sum, singularCohomologyAlgHom_of, hc]
    rw [← Finset.sum_subset hS fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.1 hn, map_zero],
      DirectSum.sum_support_of]
  exact ⟨_, hsum a Finset.subset_union_left fun n ↦ (hy n).1,
    hsum b Finset.subset_union_right fun n ↦ (hy n).2⟩

end TopCat
