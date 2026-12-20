/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.PlaneOfMaps
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Stages
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice

/-!
# The terms along a line, and Poisson's formula between them

Let `A` split a framed hermitian space `S′` over `S` along `p` and `X` split `T′` over `T` along
`q`; for `p = q = Unit` these are the splittings of `S′ = S ⊥ H` and `T′ = T ⊥ H` off one hyperbolic
plane. The space of maps `Hom(S′, T′)` (`TauCeti.FramedHermitianSpace.hom`) is split over
`Hom(S, T′)` by `A` (`TauCeti.IsotropicSplitting.homSource`) and over `Hom(S′, T)` by `X`
(`TauCeti.IsotropicSplitting.homTarget`). For an adelic `q × p` matrix `α` there are two
families of maps from the space of data of `Hom(S′, T′)` to that of `Hom(S, T)`:

* the **term along the line** `λ₊(α)`: the slice at `k_X α` of the splitting induced by `A`,
  followed by the zero term of the splitting of `Hom(S, T′)` induced by `X`;
* the **dual term along the line** `λ₋(α)`: the translate by the map `l_X α lCoord_A`, followed
  by the zero terms of the splitting induced by `X` and of the splitting of `Hom(S′, T)` induced
  by `A`.

The maps `k_X ξ kCoord_A` and `l_X ξ lCoord_A` span `q × p` hyperbolic planes in `Hom(S′, T′)`,
and `Hom(S′, T′)` splits over the orthogonal sum `H_{q × p} ⊕ Hom(S, T)` of these planes and
`Hom(S, T)` (`TauCeti.IsotropicSplitting.homPlane`). Removing the planes with `k` the second or the
first copy of `q × p` gives the two mixed models of `H_{q × p} ⊕ Hom(S, T)`, and `λ₊`, `λ₋` are the
slices of the zero term of `homPlane` in these two models. The theta expansion in each model then
gives Poisson's formula `∑_ξ θ₀(λ₊(ξ) f) = ∑_ξ θ₀(λ₋(ξ) f)`, the sums running over the rational
`q × p` matrices.

## Main definitions

* `TauCeti.IsotropicSplitting.lineTerm`, `TauCeti.IsotropicSplitting.dualLineTerm`: the two
  families of terms along the line.
* `TauCeti.IsotropicSplitting.homPlane`: the splitting of `Hom(S′, T′)` over
  `H_{q × p} ⊕ Hom(S, T)`.

## Main results

* `TauCeti.IsotropicSplitting.lineTerm_eq_slice_comp_zeroTerm`,
  `TauCeti.IsotropicSplitting.dualLineTerm_eq_slice_comp_zeroTerm`: `λ₊(α)` and `λ₋(α)` are the
  slices at `α` of the zero term of `homPlane`, for the splitting that removes the planes and for
  the one with its frames exchanged.
* `TauCeti.IsotropicSplitting.hasSum_apply_lineTerm`,
  `TauCeti.IsotropicSplitting.hasSum_apply_dualLineTerm`: both theta sums over the rational
  `q × p` matrices converge to the theta value of the zero term of `homPlane`.
* `TauCeti.IsotropicSplitting.tsum_apply_lineTerm_eq_tsum_apply_dualLineTerm`: **Poisson's
  formula along the line**, `∑_ξ θ₀(λ₊(ξ) f) = ∑_ξ θ₀(λ₋(ξ) f)`.

## References

Poisson's formula along the line is an adaptation, through the mixed models of one plane space, of
the computation of the terms along an isotropic line in the tower property of theta lifts:
S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1, and, for
unitary groups, C. Wu, *Irreducibility of theta lifting for unitary groups*, J. Number Theory 133
(2013), Proposition 3.1.

The formalization is ported from `New.Exchange.lineTerm`, `New.Exchange.planeSplitting`,
`New.Exchange.planeModel`, `New.Exchange.lineTerm_eq_comp_zeroTerm` and
`New.Exchange.tsum_lineTerm` in `src/Lib/SiegelWeil/Tower/LineTerms.lean` of the community
Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). The source treats
one line in each space (`p = q = Unit`), indexes the two families by a boolean, fixes the theta
functionals and takes the Haar probability measures; here the frames have any rank, the two
families are separate definitions, the forms `θ` are any lattice-invariant forms or theta
functionals and the measures are any right-invariant probability measures.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField LieAlgebra.Orthogonal
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram q)

/-! ### The splitting of `Hom(S′, T′)` over a hyperbolic plane space -/

section Plane

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

/-- The splitting of `Hom(S′, T′)` over the orthogonal sum `H_{q × p} ⊕ Hom(S, T)` of the
hyperbolic space spanned by the maps `k_X ξ kCoord_A` and `l_X ξ lCoord_A` and of `Hom(S, T)`,
whose frames are given in `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
def homPlane :
    IsotropicSplitting (S'.hom T').gram
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).gram
      ((q × n ⊕ q × p) ⊕ m × p) :=
  (A.kroneckerPlane X).copy (gram_hom S' T') (by rw [gram_sum, gram_hyperbolic, gram_hom])

/-- The frame `k` of `homPlane` is that of `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
@[simp] theorem homPlane_k : (A.homPlane X hc hε).k = (A.kroneckerPlane X).k := by
  rw [homPlane, copy_k]

/-- The frame `l` of `homPlane` is that of `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
@[simp] theorem homPlane_l : (A.homPlane X hc hε).l = (A.kroneckerPlane X).l := by
  rw [homPlane, copy_l]

/-- The core embedding of `homPlane` is that of `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
@[simp] theorem homPlane_ι : (A.homPlane X hc hε).ι = (A.kroneckerPlane X).ι := by
  rw [homPlane, copy_ι]

/-- The frame `l` of the splitting that removes the planes, carried into `Hom(S′, T′)` by
`homPlane`, is `k_X ⊗ kCoord_Aᵀ`: the first copy of `q × p` spans the maps `k_X ξ kCoord_A`. -/
theorem homPlane_ι_mul_removeHyperbolic_l :
    (A.homPlane X hc hε).ι * (removeHyperbolic hc hε (S.hom T) (q × p)).l = X.k ⊗ₖ A.kCoordᵀ := by
  rw [homPlane_ι, removeHyperbolic_l, ← removePlanes_l (q × p)
    (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)]
  exact A.kroneckerPlane_ι_mul_removePlanes_l X _ _

/-- The frame `k` of the splitting that removes the planes, carried into `Hom(S′, T′)` by
`homPlane`, is `l_X ⊗ lCoord_Aᵀ`: the second copy of `q × p` spans the maps `l_X ξ lCoord_A`. -/
theorem homPlane_ι_mul_removeHyperbolic_k :
    (A.homPlane X hc hε).ι * (removeHyperbolic hc hε (S.hom T) (q × p)).k = X.l ⊗ₖ A.lCoordᵀ := by
  rw [homPlane_ι, removeHyperbolic_k, ← removePlanes_k (q × p)
    (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)]
  exact A.kroneckerPlane_ι_mul_removePlanes_k X _ _

/-- The core embedding of the splitting that removes the planes, carried into `Hom(S′, T′)` by
`homPlane`, is `ι_X ⊗ ιCoord_Aᵀ`: the inclusion of `Hom(S, T)` into `Hom(S′, T′)`. -/
theorem homPlane_ι_mul_removeHyperbolic_ι :
    (A.homPlane X hc hε).ι * (removeHyperbolic hc hε (S.hom T) (q × p)).ι = X.ι ⊗ₖ A.ιCoordᵀ := by
  rw [homPlane_ι, removeHyperbolic_ι, ← removePlanes_ι (q × p)
    (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)]
  exact A.kroneckerPlane_ι_mul_removePlanes_ι X _ _

/-- The splitting of `Hom(S′, T′)` induced by `A` followed by the splitting of `Hom(S, T′)` induced
by `X` has core embedding `ι_X ⊗ ιCoord_Aᵀ`. -/
theorem homSource_comp_homTarget_ι :
    ((A.homSource T').comp (X.homTarget S)).ι = X.ι ⊗ₖ A.ιCoordᵀ := by
  simpa only [comp_ι, homSource_ι, homTarget_ι, kroneckerSource_ι, kroneckerTarget_ι] using
    A.kroneckerSource_comp_kroneckerTarget_ι X T'.isHermitian_gram T'.isUnit_gram

/-- The splitting of `Hom(S′, T′)` induced by `X` followed by the splitting of `Hom(S′, T)` induced
by `A` has core embedding `ι_X ⊗ ιCoord_Aᵀ`. -/
theorem homTarget_comp_homSource_ι :
    ((X.homTarget S').comp (A.homSource T)).ι = X.ι ⊗ₖ A.ιCoordᵀ := by
  simpa only [comp_ι, homSource_ι, homTarget_ι, kroneckerSource_ι, kroneckerTarget_ι] using
    A.kroneckerTarget_comp_kroneckerSource_ι X

end Plane

/-! ### The terms along a line -/

section LineTerm

variable {Φ : CMType E} (W : WeilData Φ)

section Positive

variable (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The **term along the line** `λ₊(α)` at an adelic `q × p` matrix `α`: the slice at `k_X α` of
the splitting of `Hom(S′, T′)` induced by `A`, followed by the zero term of the splitting of
`Hom(S, T′)` induced by `X`. The zero terms are those of the forms `θ`, `θ₁`, `θ₀` on the spaces
of data of `Hom(S′, T′)`, `Hom(S, T′)`, `Hom(S, T)` and of the measures `μ`, `μ′` on
`𝔸^{m′ × p} / E^{m′ × p}` and `𝔸^{q × n} / E^{q × n}`. -/
def lineTerm (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (X.homTarget S).zeroTerm W μ' θ₁ θ₀ ∘L (A.homSource T').slice W μ θ θ₁
    (adelicUncurry E m' p (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2))

/-- `λ₊(α)` is the slice at `k_X α` of the splitting induced by `A`, followed by the zero term of
the splitting induced by `X`. -/
theorem lineTerm_def (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α = (X.homTarget S).zeroTerm W μ' θ₁ θ₀ ∘L
      (A.homSource T').slice W μ θ θ₁
        (adelicUncurry E m' p (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2)) :=
  (rfl)

end Positive

section Negative

variable (μ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The **dual term along the line** `λ₋(α)` at an adelic `q × p` matrix `α`: the translate by the
map `l_X α lCoord_A`, followed by the zero term of the splitting of `Hom(S′, T′)` induced by `X`
and the zero term of the splitting of `Hom(S′, T)` induced by `A`. The zero terms are those of the
forms `θ`, `θ₂`, `θ₀` on the spaces of data of `Hom(S′, T′)`, `Hom(S′, T)`, `Hom(S, T)` and of the
measures `μ`, `μ′` on `𝔸^{q × n′} / E^{q × n′}` and `𝔸^{m × p} / E^{m × p}`. -/
def dualLineTerm (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (A.homSource T).zeroTerm W μ' θ₂ θ₀ ∘L (X.homTarget S').slice W μ θ θ₂
    (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
      α.2 * A.lCoord.map (algebraMap E _)))

/-- `λ₋(α)` is the slice at `α lCoord_A` of the splitting induced by `X`, that is the zero term of
the translate by `l_X α lCoord_A`, followed by the zero term of the splitting induced by `A`. -/
theorem dualLineTerm_def (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.dualLineTerm X W μ μ' θ θ₂ θ₀ α = (A.homSource T).zeroTerm W μ' θ₂ θ₀ ∘L
      (X.homTarget S').slice W μ θ θ₂ (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
        α.2 * A.lCoord.map (algebraMap E _))) :=
  (rfl)

end Negative

end LineTerm

/-! ### The vectors of the plane -/

section PlaneVectors

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

/-- The vector of the core of `homPlane` at the vector `x⁻¹ l α` of the plane, with the planes
removed with `l` the first copy of `q × p`, is the vector of the splitting of `Hom(S′, T′)` induced
by `A` along its frame `l` at `k_X α`: both are the map `k_X α kCoord_A` in adelic coordinates. -/
theorem homPlane_coreVec_removeHyperbolic_lVec
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    (A.homPlane X hc hε).coreVec
        ((removeHyperbolic hc hε (S.hom T) (q × p)).lVec (adelicUncurry E q p α)) =
      (A.homSource T').lVec
        (adelicUncurry E m' p
          (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2)) := by
  simp only [lVec_apply, coreVec_apply, infiniteSplitting_ι, finiteSplitting_ι, infiniteSplitting_l,
    finiteSplitting_l, mulVec_mulVec, homSource_l, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _), ← Matrix.map_mul,
    homPlane_ι_mul_removeHyperbolic_l, mulVec_inv_frame_hom_mul_map_kronecker]
  simp [Matrix.mul_assoc]

/-- The vector of the core of `homPlane` at the vector `x⁻¹ k α` of the plane, with the planes
removed with `k` the second copy of `q × p`, is the vector of the splitting of `Hom(S′, T′)`
induced by `X` along its frame `l` at `α lCoord_A`: both are the map `l_X α lCoord_A` in adelic
coordinates. -/
theorem homPlane_coreVec_removeHyperbolic_kVec
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    (A.homPlane X hc hε).coreVec
        ((removeHyperbolic hc hε (S.hom T) (q × p)).kVec (adelicUncurry E q p α)) =
      (X.homTarget S').lVec (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
        α.2 * A.lCoord.map (algebraMap E _))) := by
  -- Write `homTarget_l = X.l ⊗ 1` as `X.l ⊗ 1ᵀ`, the shape `P ⊗ Qᵀ` of
  -- `mulVec_inv_frame_hom_mul_map_kronecker`.
  have h₁ : X.l ⊗ₖ (1 : Matrix n' n' E) = X.l ⊗ₖ (1 : Matrix n' n' E)ᵀ := by rw [transpose_one]
  simp only [lVec_apply, coreVec_apply, kVec_apply, infiniteSplitting_ι, finiteSplitting_ι,
    infiniteSplitting_k, finiteSplitting_k, infiniteSplitting_l, finiteSplitting_l, mulVec_mulVec,
    homTarget_l, h₁, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _),
    ← Matrix.map_mul, homPlane_ι_mul_removeHyperbolic_k, mulVec_inv_frame_hom_mul_map_kronecker]
  simp [Matrix.mul_assoc]

end PlaneVectors

/-! ### The two families of terms as slices of one zero term -/

section Expansion

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
    ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range))
  (μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μP] [μP.IsAddRightInvariant]
  [IsProbabilityMeasure μR] [μR.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  {θP : W.spaceOfData (Sum.elim (Sum.elim (1 : q × p → ℤˣ) (-1)) (pairSigns t s)) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  {νP : Measure ((((q × p ⊕ q × p) ⊕ m × n → InfiniteAdeleRing E) ×
    ((q × p ⊕ q × p) ⊕ m × n → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).rationalVectors.range)}
  [IsProbabilityMeasure νP] [νP.IsAddRightInvariant]
  (hθP : IsThetaFunctional ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum
    (S.hom T)).rationalVectors νP θP)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ hθ₁ hθ₀ hθP h₄ h₇ in
/-- **The terms along the line are slices of one zero term**: `λ₊(α)` is the zero term of
`homPlane` followed by the slice at `α` of the splitting of `H_{q × p} ⊕ Hom(S, T)` that removes the
planes. Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the
rational vectors of `Hom(S′, T′)`, `θ₁`, `θ₀` and `θ_P` are theta functionals of `Hom(S, T′)`,
`Hom(S, T)` and `H_{q × p} ⊕ Hom(S, T)` for right-invariant probability measures, and all zero
terms are taken against right-invariant probability measures. -/
theorem lineTerm_eq_slice_comp_zeroTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α =
      (removeHyperbolic hc hε (S.hom T) (q × p)).slice W μR θP θ₀ (adelicUncurry E q p α) ∘L
        (A.homPlane X hc hε).zeroTerm W μP θ θP :=
  zeroTerm_comp_slice_eq_slice_comp_zeroTerm W μ μ' hθ h₄ h₇ hθ₁ hθ₀ μP μR hθP (A.homSource T')
    (X.homTarget S) (A.homPlane X hc hε) (removeHyperbolic hc hε (S.hom T) (q × p))
    (by
      rw [comp_ι, homPlane_ι_mul_removeHyperbolic_ι, homSource_comp_homTarget_ι])
    (by
      have h :=
        A.kroneckerSource_comp_kroneckerTarget_k_gram_kroneckerPlane_comp_removePlanes_k_eq_zero X
          (by rw [← gram_hom]; exact (S.hom T).isHermitian_gram)
          (by rw [← gram_hom]; exact (S.hom T).isUnit_gram) T'.isHermitian_gram T'.isUnit_gram
      simp only [comp_k, kroneckerSource_k, kroneckerSource_ι, kroneckerTarget_k,
        removePlanes_k] at h
      simpa [gram_hom] using h)
    (homPlane_coreVec_removeHyperbolic_lVec A X hc hε α)

section Dual

variable (μ₂ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ₂' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant] [IsProbabilityMeasure μ₂']
  [μ₂'.IsAddRightInvariant] {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)

include hθ hθ₂ hθ₀ hθP h₄ h₇ in
/-- **The dual terms along the line are slices of one zero term**: `λ₋(α)` is the zero term of
`homPlane` followed by the slice at `α` of the splitting of `H_{q × p} ⊕ Hom(S, T)` that removes the
planes with its frames exchanged. Here `E` contains primitive fourth and seventh roots of unity,
`θ` is invariant under the rational vectors of `Hom(S′, T′)`, `θ₂`, `θ₀` and `θ_P` are theta
functionals of `Hom(S′, T)`, `Hom(S, T)` and `H_{q × p} ⊕ Hom(S, T)` for right-invariant
probability measures, and all zero terms are taken against right-invariant probability
measures. -/
theorem dualLineTerm_eq_slice_comp_zeroTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀ α =
      (removeHyperbolic hc hε (S.hom T) (q × p)).swap.slice W μR θP θ₀ (adelicUncurry E q p α) ∘L
        (A.homPlane X hc hε).zeroTerm W μP θ θP :=
  zeroTerm_comp_slice_eq_slice_comp_zeroTerm W μ₂ μ₂' hθ h₄ h₇ hθ₂ hθ₀ μP μR hθP (X.homTarget S')
    (A.homSource T) (A.homPlane X hc hε) (removeHyperbolic hc hε (S.hom T) (q × p)).swap
    (by
      rw [comp_ι, swap_ι, homPlane_ι_mul_removeHyperbolic_ι, homTarget_comp_homSource_ι])
    (by
      have h :=
        kroneckerTarget_comp_kroneckerSource_k_gram_kroneckerPlane_comp_swap_removePlanes_k_eq_zero
          A X
          (by rw [← gram_hom]; exact (S.hom T).isHermitian_gram)
          (by rw [← gram_hom]; exact (S.hom T).isUnit_gram)
      simp only [comp_k, kroneckerSource_k, kroneckerTarget_k, kroneckerTarget_ι, swap_k,
        removePlanes_l] at h
      simpa [gram_hom] using h)
    (by rw [swap_lVec, homPlane_coreVec_removeHyperbolic_kVec])

end Dual

end Expansion

/-! ### Poisson's formula along the line -/

section Poisson

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (μ₂ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ₂' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant]
  [IsProbabilityMeasure μ₂'] [μ₂'.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  (μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
    ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range))
  [IsProbabilityMeasure μP] [μP.IsAddRightInvariant]
  {θP : W.spaceOfData (Sum.elim (Sum.elim (1 : q × p → ℤˣ) (-1)) (pairSigns t s)) →L[ℂ] ℂ}
  {νP : Measure ((((q × p ⊕ q × p) ⊕ m × n → InfiniteAdeleRing E) ×
    ((q × p ⊕ q × p) ⊕ m × n → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).rationalVectors.range)}
  [IsProbabilityMeasure νP] [νP.IsAddRightInvariant]
  (hθP : IsThetaFunctional ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum
    (S.hom T)).rationalVectors νP θP)

include hθ hθ₁ hθ₀ h₄ h₇ hθP in
/-- **The theta expansion of the terms along the line**: `∑_ξ θ₀(λ₊(ξ) f) = θ_P(ev_P f)`, the
sum running over the rational `q × p` matrices `ξ`, where `ev_P` is the zero term of `homPlane`
for a theta functional `θ_P` of `H_{q × p} ⊕ Hom(S, T)`. Here `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `Hom(S′, T′)`, `θ₁`, `θ₀`
and `θ_P` are theta functionals of `Hom(S, T′)`, `Hom(S, T)` and `H_{q × p} ⊕ Hom(S, T)` for
right-invariant probability measures, and all zero terms are taken against right-invariant
probability measures. -/
theorem hasSum_apply_lineTerm (f : W.spaceOfData (pairSigns t' s')) :
    HasSum (fun ξ : Matrix q p E ↦ θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f))
      (θP ((A.homPlane X hc hε).zeroTerm W μP θ θP f)) := by
  let μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (q × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μR := ⟨Measure.addHaarMeasure_self⟩
  simpa only [A.lineTerm_eq_slice_comp_zeroTerm X hc hε W μ μ' μP μR hθ hθ₁ hθ₀ hθP h₄ h₇,
    ContinuousLinearMap.comp_apply] using
    (removeHyperbolic hc hε (S.hom T) (q × p)).hasSum_apply_slice_adelicUncurry_map W μR
      hθP.isLatticeInvariant h₄ h₇ hθ₀ _

include hθ hθ₂ hθ₀ h₄ h₇ hθP in
/-- **The theta expansion of the dual terms along the line**: `∑_ξ θ₀(λ₋(ξ) f) = θ_P(ev_P f)`,
the sum running over the rational `q × p` matrices `ξ`, where `ev_P` is the zero term of
`homPlane` for a theta functional `θ_P` of `H_{q × p} ⊕ Hom(S, T)`. Here `E` contains primitive
fourth and seventh roots of unity, `θ` is invariant under the rational vectors of `Hom(S′, T′)`,
`θ₂`, `θ₀` and `θ_P` are theta functionals of `Hom(S′, T)`, `Hom(S, T)` and
`H_{q × p} ⊕ Hom(S, T)` for right-invariant probability measures, and all zero terms are taken
against right-invariant probability measures. -/
theorem hasSum_apply_dualLineTerm (f : W.spaceOfData (pairSigns t' s')) :
    HasSum (fun ξ : Matrix q p E ↦ θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f))
      (θP ((A.homPlane X hc hε).zeroTerm W μP θ θP f)) := by
  let μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (q × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μR := ⟨Measure.addHaarMeasure_self⟩
  simpa only [A.dualLineTerm_eq_slice_comp_zeroTerm X hc hε W μP μR hθ hθ₀ hθP h₄ h₇ μ₂ μ₂' hθ₂,
    ContinuousLinearMap.comp_apply] using
    (removeHyperbolic hc hε (S.hom T) (q × p)).swap.hasSum_apply_slice_adelicUncurry_map W μR
      hθP.isLatticeInvariant h₄ h₇ hθ₀ _

omit [IsProbabilityMeasure μP] [μP.IsAddRightInvariant] in
include hθ hθ₁ hθ₂ hθ₀ h₄ h₇ in
/-- **Poisson's formula along the line**: the theta values of the terms `λ₊(ξ) f` and of the dual
terms `λ₋(ξ) f` along the line have the same sum over the rational `q × p` matrices `ξ`. Here `E`
contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational vectors
of `Hom(S′, T′)`, `θ₁`, `θ₂` and `θ₀` are theta functionals of `Hom(S, T′)`, `Hom(S′, T)` and
`Hom(S, T)` for right-invariant probability measures, and all zero terms are taken against
right-invariant probability measures. -/
theorem tsum_apply_lineTerm_eq_tsum_apply_dualLineTerm (f : W.spaceOfData (pairSigns t' s')) :
    ∑' ξ : Matrix q p E, θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) =
      ∑' ξ : Matrix q p E, θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) := by
  obtain ⟨c, hc⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hc' := IsCMField.coe_star_mul_self_eq_neg_one hc
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  obtain ⟨νP, θP, _, _, hθP⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((FramedHermitianSpace.hyperbolic (q × p) hc' hε).sum (S.hom T))
  let μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
      ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μP := ⟨Measure.addHaarMeasure_self⟩
  rw [(A.hasSum_apply_lineTerm X W μ μ' hθ hθ₁ hθ₀ h₄ h₇ hc' hε μP hθP f).tsum_eq,
    (A.hasSum_apply_dualLineTerm X W μ₂ μ₂' hθ hθ₂ hθ₀ h₄ h₇ hc' hε μP hθP f).tsum_eq]

end Poisson

end IsotropicSplitting

end TauCeti
