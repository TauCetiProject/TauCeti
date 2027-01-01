/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Pow
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.LyingOver

/-!
# Chow groups of projective bundles: vanishing below the relative dimension

Let `S` be a scheme locally of finite type over a field `κ` and `E` a finite locally free sheaf of
constant rank `e + 1` on `S`, with projective bundle `p : P(E) = Proj_S (Sym E) ⟶ S`, smooth and
proper of relative dimension `e`, and twisting sheaf `𝒪(1)`. For `α ∈ CH_k(S)` and `i < e`,

`p_* (c₁(𝒪(1))^i ∩ p^* α) = 0` in `CH_{k+e-i}(S)`

(`Chow.properPushforward_c1Pow_twistingSheaf_flatPullback_eq_zero`). This is the vanishing half of
Fulton, *Intersection Theory*, Proposition 3.1 (a): the Segre classes
`s_j(E) ∩ α = p_* (c₁(𝒪(1))^{e+j} ∩ p^* α)` vanish for `-e ≤ j < 0` (for `j < -e` the exponent
`e + j` is negative, and `s_j(E) = 0` holds by convention). It is the case of the projective
bundle of `Chow.properPushforward_c1Pow_flatPullback_eq_zero`, which holds for every flat proper
morphism of pure relative dimension `e` and every line bundle.

Here `P(E)` parametrizes the invertible quotients of `E`. The bundle `ℙ(E)` of lines in `E` used by
Fulton is `P(E^∨)`, with the same twisting sheaf `𝒪(1)`, so the statement applies to it with `E^∨`
in place of `E`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 3.1 (a).
* [The Stacks Project, Section 42.36](https://stacks.math.columbia.edu/tag/02TV).
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Chow

open ProjectiveBundles projectiveBundle

variable (κ : Type u) [Field κ] {S : Scheme.{u}} [IsLocallyNoetherian S] [S.Over (Spec (.of κ))]
  [LocallyOfFiniteType (S ↘ Spec (.of κ))] {e : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank S (e + 1))
  [(projectiveBundle S E.obj.obj).Over (Spec (.of κ))]
  [LocallyOfFiniteType (projectiveBundle S E.obj.obj ↘ Spec (.of κ))]
  [(projection S E.obj.obj).IsOver (Spec (.of κ))]

/-- **Pushforward kills `c₁(𝒪(1))^i ∩ p^* α` for `i` below the relative dimension** (Fulton,
*Intersection Theory*, Proposition 3.1 (a), first half): for the projective bundle
`p : P(E) ⟶ S` of a finite locally free sheaf `E` of constant rank `e + 1` on a scheme locally of
finite type over a field, `i < e` and `α ∈ CH_k(S)`, the class
`p_* (c₁(𝒪(1))^i ∩ p^* α) ∈ CH_{k+e-i}(S)` vanishes. -/
theorem properPushforward_c1Pow_twistingSheaf_flatPullback_eq_zero {i : ℕ} (hi : i < e) {k : ℤ}
    (α : ChowGroup S k) :
    ChowGroup.properPushforward κ (projection S E.obj.obj)
        (c1Pow κ (LineBundleClass.mk (twistingSheaf S E.obj.obj 1)) i
          (ChowGroup.flatPullback κ (projection S E.obj.obj) e α)) = 0 :=
  properPushforward_c1Pow_flatPullback_eq_zero κ (projection S E.obj.obj) e _ hi α

end TauCeti.AlgebraicGeometry.Chow
