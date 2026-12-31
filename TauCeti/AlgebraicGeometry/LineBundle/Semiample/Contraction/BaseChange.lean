/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Contraction.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Contraction.BaseChange.Fiber

/-!
# Base change of the contraction of an invertible sheaf

Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme and `L` an invertible sheaf
on `X`, relatively globally generated for `f`, with contraction `c : X ⟶ Q`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.toContraction`). This file shows that `c` remains a
contraction after every base change `S' ⟶ S`, with `S'` arbitrary, if `S` has a cover by affine
opens `U` such that for each of them there are infinitely many `n` with `H¹(X_s, Lⁿ|X_s) = 0` for
every point `s` closed in `U`. It suffices that the opens `U` cover the image of `S'` and that `f`
is flat over them.

By construction `Q` is covered by affine opens whose preimages in `X` are nonvanishing loci of
sections of `L` over the preimages of affine opens of `S`, so the criterion
`CategoryTheory.IsPullback.isContraction_of_subsingletonCohomologyAtChartClosedPoints` applies.

The hypothesis on `H¹` cannot be dropped. Let `f : X ⟶ 𝔸¹` be a flat family of twisted cubic curves
in `ℙ³` whose fibre `X₀` over `0` is a nodal plane cubic with an embedded point (Hartshorne, Example
III.9.8.4), and `L = 𝒪_X`. Then `f` is itself the contraction of `L`, but `Γ(X₀, 𝒪)` has dimension
two, so that `X₀ ⟶ Spec k` is not a contraction.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isContraction_of_isPullback_toContraction`: the base
  change of the contraction of `L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isContraction_flat_of_fiber`: for `f` proper and
  flat over a locally Noetherian `S`, if `S` has a cover by affine opens such that, on the fibres at
  the closed points of every member, `L` is globally generated with vanishing `H¹` and infinitely
  many powers of `L`, depending on the member, have vanishing `H¹`, then `f` factors through a
  contraction, stable under every base change, to a scheme `Q` proper and flat over `S`, with a
  relatively ample class on `Q` that pulls back to `L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isContraction_pullback_snd_of_fiber`: the same
  for a power `Lᵐ`, with the hypotheses, on the same fibres, on `Lᵐ` and on infinitely many `Lᵐⁿ`.

## References

* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), §1, for the contraction of a pointed curve and its compatibility
  with base change.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example III.9.8.4.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]

/-- **The contraction of `L` remains a contraction after every base change.** Let `f : X ⟶ S` be a
proper morphism to a locally Noetherian scheme and `L` an invertible sheaf on `X`, relatively
globally generated for `f`, with contraction `c : X ⟶ Q` and `q : Q ⟶ S`. Let `g : S' ⟶ S` be any
morphism and `U i` affine opens of `S` that contain its image, such that `f` is flat at the points
over the `U i`. Suppose that, for each `i`, there are infinitely many `n` for which the power `Lⁿ`
has vanishing `H¹` on the fibre of `f` at every point closed in `U i`. Then the base change
`X ×_S S' ⟶ Q ×_S S'` of `c`, given by cartesian squares `Q' = Q ×_S S'` and `X' = X ×_Q Q'`, is a
contraction. -/
theorem isContraction_of_isPullback_toContraction
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
    {S' Q' X' : Scheme.{u}} {g : S' ⟶ S} {q' : Q' ⟶ S'} {gQ : Q' ⟶ L.contraction f hL}
    {c' : X' ⟶ Q'} {gX : X' ⟶ X} (HX : IsPullback gX c' (L.toContraction f hL) gQ)
    (HQ : IsPullback gQ q' (L.contractionToBase f hL) g)
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hg : ⨆ i, g ⁻¹ᵁ U i = ⊤)
    (hflat : ∀ i (x : X), f x ∈ U i → (f.stalkMap x).hom.Flat)
    (h₁ : ∀ i, ∃ᶠ n in Filter.atTop,
      f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L n).obj (hU i) 1) :
    IsContraction c' := by
  have hf := L.toContraction_contractionToBase f hL
  have : IsProper (L.toContraction f hL ≫ L.contractionToBase f hL) := by rwa [hf]
  refine HX.isContraction_of_subsingletonCohomologyAtChartClosedPoints HQ U hU hg
    (by rwa [hf]) fun i y _ ↦ ?_
  rw [hf]
  obtain ⟨W, s, D, hW, hD, -, hy, hs⟩ :=
    L.exists_isAffineOpen_preimage_toContraction_eq_nonvanishingLocus f hL (gQ y)
  exact ⟨L, W, s, D, hW, hD, hy, hs, h₁ i⟩

/-- **The contraction of an invertible sheaf with positivity on the fibres, compatible with base
change.** Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme and `L` an
invertible sheaf on `X`. Suppose that `S` is covered by affine opens `U i` such that, for each `i`,
the restriction of `L` to the fibre of `f` at every point closed in `U i` is globally generated with
vanishing `H¹`, and there are infinitely many `n` for which `Lⁿ` has vanishing `H¹` on the fibre at
every point closed in `U i`. Then `f` factors as `c ≫ q` with `c : X ⟶ Q` a contraction, that is,
proper with `c_* 𝒪_X = 𝒪_Q`, and `q : Q ⟶ S` proper and flat, there is a relatively ample class `b`
on `Q` with `c^* b = L`, and for every morphism `g : S' ⟶ S` the base change
`X ×_Q (Q ×_S S') ⟶ Q ×_S S'` of `c` is a contraction. -/
theorem exists_isContraction_flat_of_fiber [Flat f]
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hgen : ∀ i, ∀ (I : Ideal Γ(S, U i)) [I.IsMaximal],
      ((InvertibleSheaf.pullback (f.fiberι ((hU i).fromSpec ⟨I, inferInstance⟩))).obj
        L).IsGloballyGenerated)
    (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints L.obj (hU i) 1)
    (h₁' : ∀ i, ∃ᶠ n in Filter.atTop,
      f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L n).obj (hU i) 1) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q),
      c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ Flat q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = LineBundleClass.mk L ∧
          ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S),
            IsContraction (Limits.pullback.snd c (Limits.pullback.fst q g)) :=
  have hL := L.isRelativelyGloballyGenerated_of_fiber_of_iSup_eq_top f U hU hcov hgen h₁
  ⟨L.contraction f hL, L.toContraction f hL, L.contractionToBase f hL, L.contractionClass f hL,
    L.toContraction_contractionToBase f hL, inferInstance, inferInstance,
    L.flat_contractionToBase f hL U hU hcov h₁', L.isRelativelyAmple_contractionClass f hL,
    L.pullback_toContraction_contractionClass f hL,
    fun _ g ↦ L.isContraction_of_isPullback_toContraction f hL (.of_hasPullback _ _)
      (.of_hasPullback _ g) U hU (g.iSup_preimage_eq_top hcov)
      (fun _ x _ ↦ Flat.stalkMap f x) h₁'⟩

/-- **The contraction of a power of an invertible sheaf with positivity on the fibres, compatible
with base change.** Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme, `L` an
invertible sheaf on `X` and `m` a natural number. Suppose that `S` is covered by affine opens `U i`
such that, for each `i`, the restriction of `Lᵐ` to the fibre of `f` at every point closed in `U i`
is globally generated with vanishing `H¹`, and there are infinitely many `n` for which `Lᵐⁿ` has
vanishing `H¹` on the fibre at every point closed in `U i`. Then `f` factors as `c ≫ q` with
`c : X ⟶ Q` a contraction and `q : Q ⟶ S` proper and flat, there is a relatively ample class `b` on
`Q` with `c^* b = Lᵐ`, and for every morphism `g : S' ⟶ S` the base change
`X ×_Q (Q ×_S S') ⟶ Q ×_S S'` of `c` is a contraction.

In particular this holds for `m = m₀ + 1` when for every `k ≥ m₀` the restriction of `Lᵏ` to
every fibre is globally generated with vanishing `H¹`. -/
theorem exists_isContraction_pullback_snd_of_fiber [Flat f] (m : ℕ)
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hgen : ∀ i, ∀ (I : Ideal Γ(S, U i)) [I.IsMaximal],
      ((InvertibleSheaf.pullback (f.fiberι ((hU i).fromSpec ⟨I, inferInstance⟩))).obj
        (TauCeti.tensorPow L m)).IsGloballyGenerated)
    (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L m).obj (hU i) 1)
    (h₁' : ∀ i, ∃ᶠ n in Filter.atTop,
      f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L (m * n)).obj (hU i) 1) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q),
      c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ Flat q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = LineBundleClass.mk L ^ m ∧
          ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S),
            IsContraction (Limits.pullback.snd c (Limits.pullback.fst q g)) := by
  obtain ⟨Q, c, q, b, hf, hc, hq, hfl, hb, h, hg⟩ :=
    (TauCeti.tensorPow L m).exists_isContraction_flat_of_fiber f U hU hcov hgen h₁ fun i ↦
      (h₁' i).mono fun n hn ↦
        have ⟨e⟩ := L.nonempty_tensorPow_tensorPow_iso m n
        hn.of_iso e.symm
  exact ⟨Q, c, q, b, hf, hc, hq, hfl, hb, h.trans (LineBundleClass.mk_tensorPow L _), hg⟩

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
