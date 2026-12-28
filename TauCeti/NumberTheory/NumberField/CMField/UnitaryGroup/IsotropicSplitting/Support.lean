/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Idempotent
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix

/-!
# Cuts of adelic unipotent and Levi elements

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames
(`TauCeti.FramedHermitianSpace`) and `D` a rational isotropic splitting of `V` over `V₀`. For a set
`S` of finite places stable under conjugation, the cut `TauCeti.adelicUnitaryGroup.cut E s S hS g`
of an element `g` of the adelic unitary group `G(V)` has the components of `g` at the places of
`S` and `1` at all other places, archimedean or finite.

The cut of an adelic unipotent element `n(c, b)` of `D` is the adelic unipotent element with
archimedean parameters `0` and finite parameters multiplied by the indicator `e_S` of `S`. On
general linear groups this is `TauCeti.IsotropicSplitting.coe_unipotent_smul_smul`: scaling the
parameters by a self-adjoint idempotent `e` gives the cut `e n(c, b) + (1 - e) 1` along `e`.

Likewise the cut of an adelic Levi element `m(a, g₀)` is the adelic Levi element of the cuts: of
`a` with archimedean component `1` and finite component cut along `e_S`, and of `g₀` along `S`. On
general linear groups this is `TauCeti.IsotropicSplitting.coe_levi_cutGL`.

The finite component of a central element `z_D(0, N)` lies in the integral points `K₀` when the
finite adelic frame of `D` and the matrix `N` are integral.

## Main results

* `TauCeti.IsotropicSplitting.cut_adelicUnipotent`: the cut along `S` of an adelic unipotent
  element is an adelic unipotent element.
* `TauCeti.IsotropicSplitting.cut_adelicLevi`: the cut along `S` of an adelic Levi element is an
  adelic Levi element.
* `TauCeti.IsotropicSplitting.cut_adelicCenter`: the cut along `S` of the central element `z_D(M)`
  is `z_D(0, e_S M_f)`.
* `TauCeti.IsotropicSplitting.finitePart_adelicCenter_zero_mem_integralAdelicUnitaryGroup`:
  `z_D(0, N)` lies in `K₀` when the finite frame `k` of `D` and `N` are integral.

## Attribution

`cut_adelicUnipotent` and `cut_adelicCenter` are adapted from
`New.Exchange.closurePart_radicalElement` and `New.Exchange.closurePart_radicalCentre` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where the cut is `New.Exchange.closurePart`.
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {j : Eˣ} (hj : star (j : E) = -j)

/-- **The cut of an adelic unipotent element** along a conjugation-stable set `S` of finite places
is the adelic unipotent element with archimedean parameters `0` and finite parameters multiplied by
the indicator `e_S` of `S`. -/
@[simp]
theorem cut_adelicUnipotent (D : IsotropicSplitting V.gram V₀.gram p)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.cut E s S hS (D.adelicUnipotent hj c b) =
      D.adelicUnipotent hj (0, FiniteAdeleRing.indicatorOne (K := E) S • c.2)
        (0, FiniteAdeleRing.indicatorOne (K := E) S • b.2) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp [adelicUnitaryGroup.cut_apply, unipotent_zero_zero]
  · rw [adelicUnitaryGroup.cut_apply, adelicUnitaryGroup.coe_ofFinite,
      finiteAdelicUnitaryGroup.coe_cut, adelicUnitaryGroup.coe_finitePart, adelicUnipotent_snd,
      adelicUnipotent_snd,
      coe_unipotent_smul_smul _ _ (FiniteAdeleRing.isIdempotentElem_indicatorOne S)
        (by rw [FiniteAdeleRing.star_indicatorOne, hS])]

/-- **The cut of an adelic Levi element** `m(a, g₀)` along a conjugation-stable set `S` of finite
places is the adelic Levi element of `a'` and of the cut of `g₀` along `S`, where `a'` has
archimedean component `1` and finite component the cut `e_S a_f + (1 - e_S) 1` of `a_f` along the
indicator `e_S` of `S`. -/
theorem cut_adelicLevi (D : IsotropicSplitting V.gram V₀.gram p)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    adelicUnitaryGroup.cut E s S hS (D.adelicLevi x) =
      D.adelicLevi ((1, (FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL x.1.2),
        adelicUnitaryGroup.cut E s₀ S hS x.2) := by
  have hse : star (FiniteAdeleRing.indicatorOne (K := E) S) = FiniteAdeleRing.indicatorOne S := by
    rw [FiniteAdeleRing.star_indicatorOne, hS]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · -- At the archimedean places both sides are `1`.
    rw [adelicUnitaryGroup.cut_apply s hS, adelicUnitaryGroup.coe_ofFinite, adelicLevi_fst]
    dsimp only
    rw [adelicUnitaryGroup.infinitePart_cut, Prod.mk_one_one, map_one, OneMemClass.coe_one]
  · -- At the finite places this is `coe_levi_cutGL` for the finite adelic frames, once the cut of
    -- `g₀_f` is written as an element of the unitary group of `1_{n₀}`.
    have hg : MulEquiv.subgroupCongr unitaryGroupOf_one.symm
          (finiteAdelicUnitaryGroup.cut E n₀ S hS (adelicUnitaryGroup.finitePart E s₀ x.2)) =
        ⟨_, (FiniteAdeleRing.isIdempotentElem_indicatorOne S).cutGL_mem_unitaryGroupOf hse
          (MulEquiv.subgroupCongr unitaryGroupOf_one.symm
            (adelicUnitaryGroup.finitePart E s₀ x.2)).property⟩ :=
      Subtype.ext (by simp only [MulEquiv.subgroupCongr_apply, finiteAdelicUnitaryGroup.coe_cut])
    rw [adelicUnitaryGroup.cut_apply s hS, adelicUnitaryGroup.coe_ofFinite,
      finiteAdelicUnitaryGroup.coe_cut, adelicUnitaryGroup.coe_finitePart, adelicLevi_snd,
      adelicLevi_snd]
    dsimp only
    rw [adelicUnitaryGroup.finitePart_cut, hg,
      D.finiteSplitting.coe_levi_cutGL (FiniteAdeleRing.isIdempotentElem_indicatorOne S) hse]

/-- **The cut of a central element** `z_D(M)` along a conjugation-stable set `S` of finite places
is `z_D(0, e_S M_f)`, for the indicator `e_S` of `S`. -/
@[simp]
theorem cut_adelicCenter (D : IsotropicSplitting V.gram V₀.gram p)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.cut E s S hS (D.adelicCenter M) =
      D.adelicCenter (0, FiniteAdeleRing.indicatorOne (K := E) S • M.2) := by
  have hse : star (FiniteAdeleRing.indicatorOne (K := E) S) = FiniteAdeleRing.indicatorOne S := by
    rw [FiniteAdeleRing.star_indicatorOne, hS]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp [adelicUnitaryGroup.cut_apply]
  · rw [adelicUnitaryGroup.cut_apply, adelicUnitaryGroup.coe_ofFinite,
      finiteAdelicUnitaryGroup.coe_cut, adelicUnitaryGroup.coe_finitePart, adelicCenter_snd,
      adelicCenter_snd]
    refine Units.ext ?_
    rw [IsIdempotentElem.val_cutGL, val_shear, val_shear]
    simp only [conjTranspose_smul, hse, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    module

/-- The element `z_D(0, N)` lies in `K₀` when the finite frame `k` of `D` and the matrix `N` are
integral. -/
theorem finitePart_adelicCenter_zero_mem_integralAdelicUnitaryGroup
    (D : IsotropicSplitting V.gram V₀.gram p)
    (hk : ∀ i j, D.finiteSplitting.k i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    {N : Matrix p p 𝔸ᶠ[E]} (hN : ∀ i j, N i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    adelicUnitaryGroup.finitePart E s (D.adelicCenter (0, N)) ∈
      integralAdelicUnitaryGroup E n := by
  rw [mem_integralAdelicUnitaryGroup_iff, adelicUnitaryGroup.coe_finitePart, adelicCenter_snd,
    val_shear, lCoord_def, Matrix.mul_one]
  intro i j
  refine add_mem ?_ (mul_apply_mem (mul_apply_mem hk (fun a b ↦ sub_mem (hN a b)
    (conjTranspose_apply_mem_integralAdeles hN a b)))
      (conjTranspose_apply_mem_integralAdeles hk) i j)
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

end IsotropicSplitting

end TauCeti
