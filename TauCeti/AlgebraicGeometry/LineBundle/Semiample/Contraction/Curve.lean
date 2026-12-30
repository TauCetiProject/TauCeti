/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Contraction.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.DimensionOne

/-!
# The contraction of an invertible sheaf on a family of curves

Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme with fibres of dimension at
most one, and `L` an invertible sheaf on `X`. Suppose that `S` is covered by affine opens such that,
for one natural number `m`, the restriction of `Lᵐ` to the fibre over every point closed in one of
them is globally generated with vanishing `H¹`. Then `f` factors through a contraction `c : X ⟶ Q`
to a scheme `Q` proper and flat over `S`, with a relatively ample class on `Q` that pulls back to
`Lᵐ`, and `c` remains a contraction after every base change `S' ⟶ S`.

For fibres of any dimension
`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isContraction_pullback_snd_of_fiber` asks
moreover for the vanishing of `H¹` on these fibres for infinitely many powers of `Lᵐ`. On a fibre of
dimension at most one the vanishing for `Lᵐ` gives it for all its positive powers
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.subsingleton_cohomology_one_fiber_tensorPow`).

## Main result

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isContraction_pullback_snd_of_curve`: the
  contraction of a power of an invertible sheaf on a family of curves.

## References

* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), §1, for the contraction of a pointed curve.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)

/-- **The contraction of a power of an invertible sheaf on a family of curves.** Let `f : X ⟶ S` be
a proper flat morphism to a locally Noetherian scheme with fibres of dimension at most one, `L` an
invertible sheaf on `X` and `m` a natural number. Suppose that `S` is covered by affine opens `U i`
such that, for each `i`, the restriction of `Lᵐ` to the fibre of `f` at every point closed in `U i`
is globally generated with vanishing `H¹`. Then `f` factors as `c ≫ q` with `c : X ⟶ Q` a
contraction and `q : Q ⟶ S` proper and flat, there is a relatively ample class `b` on `Q` with
`c^* b = Lᵐ`, and for every morphism `g : S' ⟶ S` the base change `X ×_Q (Q ×_S S') ⟶ Q ×_S S'` of
`c` is a contraction. -/
theorem exists_isContraction_pullback_snd_of_curve [IsProper f] [Flat f]
    [IsLocallyNoetherian S] [RelativeDimensionLE 1 f] (m : ℕ)
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hgen : ∀ i, ∀ (I : Ideal Γ(S, U i)) [I.IsMaximal],
      ((InvertibleSheaf.pullback (f.fiberι ((hU i).fromSpec ⟨I, inferInstance⟩))).obj
        (TauCeti.tensorPow L m)).IsGloballyGenerated)
    (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L m).obj (hU i) 1) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q),
      c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ Flat q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = LineBundleClass.mk L ^ m ∧
          ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S),
            IsContraction (Limits.pullback.snd c (Limits.pullback.fst q g)) :=
  L.exists_isContraction_pullback_snd_of_fiber f m U hU hcov hgen h₁ fun i ↦
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      have ⟨e⟩ := L.nonempty_tensorPow_tensorPow_iso m n
      Scheme.Hom.SubsingletonCohomologyAtChartClosedPoints.of_iso (fun I _ ↦
        (TauCeti.tensorPow L m).subsingleton_cohomology_one_fiber_tensorPow f
          (mod_cast RelativeDimensionLE.topologicalKrullDim_fiber_le (f := f) _) (hgen i I) (h₁ i I)
          hn) e⟩).frequently

end TauCeti.AlgebraicGeometry.InvertibleSheaf
