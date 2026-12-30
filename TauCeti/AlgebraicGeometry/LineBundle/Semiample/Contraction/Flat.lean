/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Contraction
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Normalization

/-!
# Flatness of the target of the contraction of an invertible sheaf

Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme and `L` an invertible
sheaf on `X` that is relatively globally generated for `f`, with contraction `c : X ⟶ Q` and
structure morphism `q : Q ⟶ S` (`TauCeti.AlgebraicGeometry.InvertibleSheaf.toContraction`,
`contractionToBase`). If `S` has a cover by affine opens such that for every member `U` there are
infinitely many `n` with `H¹(X_s, Lⁿ|X_s) = 0` for every point `s` closed in `U`, then `Q` is flat
over `S`. The exponents `n` may depend on `U`.

Indeed, for such `U` and `n` the sections of `Lⁿ` over the preimage of `U` form a projective module
over `Γ(U, 𝒪_S)`. Since `Q` is the normalization in `X` of the projective bundle `P_S(f_* L)`, and
`L` is the pullback of `𝒪(1)`, the flatness of `Q` follows by
`AlgebraicGeometry.Scheme.Modules.flat_fromNormalization_comp_projection`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.flat_contractionToBase`: the flatness just stated.

## References

* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), 161–199, §1 and Proposition 2.1, p. 174. There the contraction is the
  relative homogeneous spectrum of the algebra of sections of the powers of the sheaf; here it is
  the Stein factorization of the morphism given by the sections of `L`.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, the proof of Theorem III.9.9.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S) [IsProper f] [Flat f]
  [IsLocallyNoetherian S]

/-- **The target of the contraction is flat over the base.** Let `f : X ⟶ S` be a proper flat
morphism to a locally Noetherian scheme and `L` an invertible sheaf on `X` that is relatively
globally generated for `f`. If `S` is covered by affine opens `U i` such that, for each `i`, there
are infinitely many `n` for which the power `Lⁿ` has vanishing `H¹` on the fibre of `f` at every
point closed in `U i`, then the target `Q` of the contraction of `L` is flat over `S`. -/
theorem flat_contractionToBase (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h₁ : ∀ i, ∃ᶠ n in Filter.atTop,
      f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L n).obj (hU i) 1) :
    Flat (L.contractionToBase f hL) := by
  rw [contractionToBase_def]
  refine Scheme.Modules.flat_fromNormalization_comp_projection _ _
    (L.relativeProjectiveMap_projection f hL) (L.relativeProjectiveMapTwistIso f hL) U hU hcov
    fun i ↦ (h₁ i).mono fun n hn ↦ ?_
  rw [← tensorPow_obj]
  -- The sections of `Lⁿ` over `f⁻¹ (U i)` are projective over `Γ(U i, 𝒪_S)`.
  let := Module.compHom Γ((TauCeti.tensorPow L n).obj, f ⁻¹ᵁ U i) (f.app (U i)).hom
  have := f.projective_sections_preimage_of_subsingletonCohomologyAtChartClosedPoints
    (TauCeti.tensorPow L n).obj
    (fun x _ ↦ (TauCeti.tensorPow L n).obj.flat_stalk_over_target f x) (hU i) hn
  exact Module.Flat.of_projective

end TauCeti.AlgebraicGeometry.InvertibleSheaf
