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
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isContraction_flat_of_fiber`: for `f` proper and
  flat over a locally Noetherian `S`, if `S` has a cover by affine opens such that, on the fibres at
  the closed points of every member, `L` is globally generated with vanishing `H¹` and infinitely
  many powers of `L`, depending on the member, have vanishing `H¹`, then `f` factors through a
  contraction to a scheme `Q` proper and flat over `S`, with a relatively ample class on `Q` that
  pulls back to `L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isContraction_flat_pullback_eq_pow_of_fiber`:
  the same for a power `Lᵐ`, with the hypotheses, on the same fibres, on `Lᵐ` and on infinitely
  many `Lᵐⁿ`.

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

/-- **The contraction of an invertible sheaf with positivity on the fibres, to a flat scheme.**
Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme and `L` an invertible
sheaf on `X`. Suppose that `S` is covered by affine opens `U i` such that, for each `i`, the
restriction of `L` to the fibre of `f` at every point closed in `U i` is globally generated with
vanishing `H¹`, and there are infinitely many `n` for which `Lⁿ` has vanishing `H¹` on the fibre at
every point closed in `U i`. Then `f` factors as `c ≫ q` with `c : X ⟶ Q` a contraction, that is,
proper with `c_* 𝒪_X = 𝒪_Q`, and `q : Q ⟶ S` proper and flat, and there is a relatively ample class
`b` on `Q` with `c^* b = L`. -/
theorem exists_isContraction_flat_of_fiber
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hgen : ∀ i, ∀ (I : Ideal Γ(S, U i)) [I.IsMaximal],
      ((pullback (f.fiberι ((hU i).fromSpec ⟨I, inferInstance⟩))).obj L).IsGloballyGenerated)
    (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints L.obj (hU i) 1)
    (h₁' : ∀ i, ∃ᶠ n in Filter.atTop,
      f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L n).obj (hU i) 1) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q),
      c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ Flat q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = LineBundleClass.mk L :=
  have hL := L.isRelativelyGloballyGenerated_of_fiber_of_iSup_eq_top f U hU hcov hgen h₁
  ⟨L.contraction f hL, L.toContraction f hL, L.contractionToBase f hL, L.contractionClass f hL,
    L.toContraction_contractionToBase f hL, inferInstance, inferInstance,
    L.flat_contractionToBase f hL U hU hcov h₁', L.isRelativelyAmple_contractionClass f hL,
    L.pullback_toContraction_contractionClass f hL⟩

/-- **The contraction of a power of an invertible sheaf with positivity on the fibres.** Let
`f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme, `L` an invertible sheaf on
`X` and `m` a natural number. Suppose that `S` is covered by affine opens `U i` such that, for each
`i`, the restriction of `Lᵐ` to the fibre of `f` at every point closed in `U i` is globally
generated with vanishing `H¹`, and there are infinitely many `n` for which `Lᵐⁿ` has vanishing `H¹`
on the fibre at every point closed in `U i`. Then `f` factors as `c ≫ q` with `c : X ⟶ Q` a
contraction and `q : Q ⟶ S` proper and flat, and there is a relatively ample class `b` on `Q` with
`c^* b = Lᵐ`.

In particular this holds for `m = m₀ + 1` when for every `k ≥ m₀` the restriction of `Lᵏ` to
every fibre is globally generated with vanishing `H¹`. -/
theorem exists_isContraction_flat_pullback_eq_pow_of_fiber (m : ℕ)
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hgen : ∀ i, ∀ (I : Ideal Γ(S, U i)) [I.IsMaximal],
      ((pullback (f.fiberι ((hU i).fromSpec ⟨I, inferInstance⟩))).obj
        (TauCeti.tensorPow L m)).IsGloballyGenerated)
    (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L m).obj (hU i) 1)
    (h₁' : ∀ i, ∃ᶠ n in Filter.atTop,
      f.SubsingletonCohomologyAtChartClosedPoints (TauCeti.tensorPow L (m * n)).obj (hU i) 1) :
    ∃ (Q : Scheme.{u}) (c : X ⟶ Q) (q : Q ⟶ S) (b : LineBundleClass Q),
      c ≫ q = f ∧ IsContraction c ∧ IsProper q ∧ Flat q ∧ b.IsRelativelyAmple q ∧
        LineBundleClass.pullback c b = LineBundleClass.mk L ^ m := by
  obtain ⟨Q, c, q, b, hf, hc, hq, hfl, hb, h⟩ :=
    (TauCeti.tensorPow L m).exists_isContraction_flat_of_fiber f U hU hcov hgen h₁ fun i ↦
      (h₁' i).mono fun n hn I _ ↦
        have ⟨e⟩ := L.nonempty_tensorPow_tensorPow_iso m n
        (subsingleton_cohomology_congr ((Scheme.Modules.pullback _).mapIso e) 1).mpr (hn I)
  exact ⟨Q, c, q, b, hf, hc, hq, hfl, hb, h.trans (LineBundleClass.mk_tensorPow L _)⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
