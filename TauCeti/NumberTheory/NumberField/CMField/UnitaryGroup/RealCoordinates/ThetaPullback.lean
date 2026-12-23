/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.FrameProduct
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.CubicSection
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Pullback
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.FrameMatrix

/-!
# Pullback of CM theta sections along a tight frame

Let `E` be a CM field with CM type `Φ` and Weil data `W`, and let `w : I → E` be a tight frame of
real frame bound `M` with multiplicities `m : I → ℕ` for `Φ`. Using the real-coordinate frame
matrix `TauCeti.WeilData.frameMatrix` at scale `b` satisfying
`covolume L.lattice = ‖b‖² * M / (2 * τ W.j)` at every infinite place `τ`, pulling back degree-`m
i.1` theta sections (in particular monomial sections of weighted degree `m i.1`) of a CM point
`(L, t)` for `d ≡ 7 mod 8` along the rows of `W.frameMatrix n b w` produces a theta function for
any Appell–Humbert datum `D` on a subgroup `Λ ⊂ ℂ^{Φ × n}` whose rows carry `Λ` into `L.lattice`
and which has the standard Fock form and canonical semicharacter for `conj (cmOmega d)`
(`TauCeti.WeilData.prod_frameMatrix_mem_thetaSpace`,
`TauCeti.WeilData.prod_monomialSection_frameMatrix_mem_thetaSpace`). The rows of the frame matrix
are a Riemann tuple from the forms of the degree-`m i.1` data of `L` to `u* z`
(`TauCeti.WeilData.isRiemannTuple_frameMatrix`).

## Provenance

Adapted from the pullback step of `New.Parameters.exists_isResolutionProduct_of_isTightFrame` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `New.Parameters` to arbitrary `WeilData` and
`PeriodPair` via `TauCeti.AppellHumbertData.prod_mulVec_mem_thetaSpace_of_tightFrame`.

## References

* J. H. Conway, N. J. A. Sloane, *Low-dimensional lattices V*, Proc. Roy. Soc. London Ser. A 426
  (1989), 211–232.
* T. Finis, *Divisibility of anticyclotomic L-functions and theta functions with complex
  multiplication*, Ann. of Math. 163 (2006), 767–807.
-/

public section
noncomputable section

open Complex Matrix NumberField
open scoped Real ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
variable {n : Type*} [DecidableEq n] {I : Type*}

/-- **The rows of the frame matrix are a Riemann tuple.** For a tight frame `w` of real frame
bound `M` with multiplicities `m` and a scale `b` with `covolume L.lattice = ‖b‖² * M / (2 * τ W.j)`
at every infinite place `τ`, the rows of `W.frameMatrix n b w` are a Riemann tuple, with zero
vectors, from the forms of the degree-`m i.1` data of `L` to the standard form `u* z`. -/
theorem isRiemannTuple_frameMatrix [DecidableEq (InfinitePlace E)] [Fintype n] [Fintype I]
    {L : PeriodPair} {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j)) :
    IsRiemannTuple (fun i : I × n ↦ (m i.1 • ZLattice.sigmaSignData L.lattice).form)
      (Fock.starDotProductForm (InfinitePlace E × n))
      (fun i ↦ (ContinuousLinearMap.proj i).comp (Matrix.mulVecCLM (W.frameMatrix n b w))) 0 := by
  classical
  simpa only [AppellHumbertData.form_nsmul] using
    IsRiemannTuple.of_smul_conjTranspose_mul_diagonal_mul_eq_one
      (W.smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one (n := n)
        (ZLattice.covolume_pos L.lattice) hw harea)
      (B := (ZLattice.sigmaSignData L.lattice).form)
      (c := ((π / ZLattice.covolume L.lattice : ℝ) : ℂ)) fun u v ↦ by
        simp [ZLattice.form_sigmaSignData_apply, div_eq_mul_inv, mul_assoc]

/-- **Pullback of CM theta sections along a tight frame.** Let `(L, t)` be a CM point with
`d ≡ 7 mod 8` and let `w : I → E` be a tight frame of real frame bound `M` with multiplicities `m`
such that `covolume L.lattice = ‖b‖² * M / (2 * τ W.j)` at every infinite place `τ`. If every row
of `W.frameMatrix n b w` maps `Λ` into `L.lattice`, then pulling back degree-`m i.1` sections of
`(L, t)` along the rows of `W.frameMatrix n b w` produces a theta function for any Appell–Humbert
datum `D` on `Λ` with the standard Fock form `u* z` and canonical semicharacter for
`conj (cmOmega d)`. -/
theorem prod_frameMatrix_mem_thetaSpace [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I]
    {L : PeriodPair} {d : ℕ} {t : ℂ} (hcm : L.IsCMPoint d t) (hd : d % 8 = 7)
    {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j))
    {f : I × n → ℂ → ℂ}
    (hf : ∀ i, f i ∈ (m i.1 • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    {Λ : Submodule ℤ (InfinitePlace E × n → ℂ)} (D : AppellHumbertData Λ)
    (hD : D.form = Fock.starDotProductForm (InfinitePlace E × n))
    (hL : ∀ i, ∀ l ∈ Λ, (W.frameMatrix n b w *ᵥ l) i ∈ L.lattice)
    (hχ : ∀ l : Λ,
      D.semichar l = Circle.exp (π * D.riemannForm l (conj (cmOmega d) • (l : _ → ℂ)))) :
    (fun z ↦ ∏ i : I × n, f i ((W.frameMatrix n b w *ᵥ z) i)) ∈ D.thetaSpace := by
  classical
  let Eθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  refine AppellHumbertData.prod_mulVec_mem_thetaSpace_of_tightFrame D Eθ (W.frameMatrix n b w)
    (fun i : I × n ↦ m i.1) ((π / ZLattice.covolume L.lattice : ℝ) : ℂ) (conj (cmOmega d))
    hf hL
    (W.smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one
      (ZLattice.covolume_pos L.lattice) hw harea)
    hD (fun u v ↦ by
      simp [Eθ, ZLattice.form_sigmaSignData_apply, div_eq_mul_inv, mul_assoc])
    hχ (fun l ↦ hcm.semichar_translatedTheta_eq_circleExp hd l)

/-- **Pullback of monomial sections along a tight frame.** Specialization of
`TauCeti.WeilData.prod_frameMatrix_mem_thetaSpace` to monomial sections of weighted degree `m i.1`
of a CM point `(L, t)` with `d ≡ 7 mod 8` (no normalization assumption on `a₁` is required). -/
theorem prod_monomialSection_frameMatrix_mem_thetaSpace [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I]
    {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} (hcm : L.IsCMPoint d t)
    (hd : d % 8 = 7) {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j))
    (x : I × n → ℕ × ℕ × ℕ) (hx : ∀ i, (x i).1 + 2 * (x i).2.1 + 3 * (x i).2.2 = m i.1)
    {Λ : Submodule ℤ (InfinitePlace E × n → ℂ)} (D : AppellHumbertData Λ)
    (hD : D.form = Fock.starDotProductForm (InfinitePlace E × n))
    (hL : ∀ i, ∀ l ∈ Λ, (W.frameMatrix n b w *ᵥ l) i ∈ L.lattice)
    (hχ : ∀ l : Λ,
      D.semichar l = Circle.exp (π * D.riemannForm l (conj (cmOmega d) • (l : _ → ℂ)))) :
    (fun z ↦ ∏ i : I × n,
        L.monomialSection t a₁ (x i).1 (x i).2.1 (x i).2.2 ((W.frameMatrix n b w *ᵥ z) i)) ∈
      D.thetaSpace :=
  W.prod_frameMatrix_mem_thetaSpace hcm hd hw harea
    (fun i ↦ hx i ▸ L.monomialSection_mem_thetaSpace hcm.two_mul_mem a₁ (x i).1 (x i).2.1 (x i).2.2)
    D hD hL hχ

end TauCeti.WeilData
