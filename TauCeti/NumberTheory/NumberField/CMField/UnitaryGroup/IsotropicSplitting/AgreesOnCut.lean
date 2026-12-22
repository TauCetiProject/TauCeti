/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

/-!
# Points that agree with another point at a set of finite places

Let `D` be an isotropic splitting of a hermitian space with adelic frame `k`, and let `S` be a set
of finite places of the CM field `E` stable under conjugation, with indicator adele `e_S`. A point
`X` of the adelic unitary group **agrees with `g` on `S`**
(`TauCeti.IsotropicSplitting.AgreesOnCut`) when `X` and `g` have the same components at the places
of `S` (their cuts along `S` are equal) and `X` fixes `k` at every other place, archimedean or
finite (`X` lies in the stabiliser of `(1, 1 - e_S) k`).

## Main results

* `TauCeti.IsotropicSplitting.AgreesOnCut.cut_self`: the cut of `g` along `S` agrees with `g`.
* `TauCeti.IsotropicSplitting.AgreesOnCut.mul`, `TauCeti.IsotropicSplitting.AgreesOnCut.mul_left`,
  `TauCeti.IsotropicSplitting.AgreesOnCut.adelicLineShift_mul`: agreement is stable under
  products, and under left multiplication by points fixing the frame off `S`, such as the line
  shifts `n_u(a)`.
* `TauCeti.IsotropicSplitting.AgreesOnCut.finitePart_mul_k`: if `g_f k = k γ` and `X` agrees with
  `g` on `S`, then `X_f k = k (e_S γ + (1 - e_S))`.
* `TauCeti.IsotropicSplitting.ofFinite_mem_frameStabilizer`: a finite point supported on `S` fixes
  the frame off `S`.

## References

The structure and its lemmas follow `New.Exchange.AgreesOnClosure`,
`New.Exchange.AgreesOnClosure.closurePart_self`, `New.Exchange.AgreesOnClosure.mul`,
`New.Exchange.AgreesOnClosure.lineShift_mul`, `New.Exchange.AgreesOnClosure.actsOnFrame` and
`New.Exchange.mem_frameStabilizer_of_mem_supportedOn` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0). There a point is cut
along `S ∪ conj S` by `closurePart`; here `S` is assumed stable under conjugation and the cut is
`TauCeti.adelicUnitaryGroup.cut`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)

/-- The point `X` **agrees with `g` on `S`**: `X` and `g` have the same components at the places
of `S`, and `X` fixes the frame `k` of `D` at all other places, archimedean or finite. -/
structure AgreesOnCut (X g : adelicUnitaryGroup E s) : Prop where
  /-- `X` and `g` have the same cut along `S`. -/
  cut_eq : adelicUnitaryGroup.cut E s S hS X = adelicUnitaryGroup.cut E s S hS g
  /-- `X` fixes the frame of `D` off `S`. -/
  mem_frameStabilizer : X ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S)

variable {D} in
include hS in
/-- A finite point supported on `S` fixes the frame of `D` off `S`. -/
theorem ofFinite_mem_frameStabilizer {h : finiteAdelicUnitaryGroup E n}
    (hh : h ∈ finiteAdelicUnitaryGroup.supportedOn E n S) :
    adelicUnitaryGroup.ofFinite E s h ∈
      D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S) := by
  rw [mem_frameStabilizer_iff_smul_mul_eq]
  refine ⟨by simp, ?_⟩
  rw [adelicUnitaryGroup.coe_ofFinite, ← (finiteAdelicUnitaryGroup.cut_eq_self_iff hS).2 hh,
    finiteAdelicUnitaryGroup.val_cut]
  set e := FiniteAdeleRing.indicatorOne (K := E) S
  have he : IsIdempotentElem e := FiniteAdeleRing.isIdempotentElem_indicatorOne S
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul]
  rw [show (1 - e) * e = 0 by rw [sub_mul, one_mul, he.eq, sub_self], he.one_sub.eq,
    zero_smul, zero_add]

namespace AgreesOnCut

variable {D hS}

/-- The cut of `g` along `S` agrees with `g` on `S`. -/
theorem cut_self (g : adelicUnitaryGroup E s) :
    AgreesOnCut D hS (adelicUnitaryGroup.cut E s S hS g) g := by
  refine ⟨?_, ?_⟩
  · simp only [adelicUnitaryGroup.cut_apply, adelicUnitaryGroup.finitePart_ofFinite,
      finiteAdelicUnitaryGroup.cut_cut, Set.inter_self]
  · set e := FiniteAdeleRing.indicatorOne (K := E) S
    have he : IsIdempotentElem e := FiniteAdeleRing.isIdempotentElem_indicatorOne S
    rw [mem_frameStabilizer_iff_smul_mul_eq]
    refine ⟨?_, ?_⟩
    · simp [adelicUnitaryGroup.cut_apply]
    · simp only [adelicUnitaryGroup.cut_apply, adelicUnitaryGroup.coe_ofFinite,
        finiteAdelicUnitaryGroup.val_cut, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        smul_add, smul_smul]
      rw [show (1 - e) * e = 0 by rw [sub_mul, one_mul, he.eq, sub_self], he.one_sub.eq,
        zero_smul, zero_add]

/-- If `X` and `Y` agree with `g` and `h` on `S`, then `X * Y` agrees with `g * h` on `S`. -/
theorem mul {X Y g h : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g)
    (hY : AgreesOnCut D hS Y h) : AgreesOnCut D hS (X * Y) (g * h) :=
  ⟨by rw [map_mul, map_mul, hX.cut_eq, hY.cut_eq],
    mul_mem hX.mem_frameStabilizer hY.mem_frameStabilizer⟩

/-- Left multiplication by a point `Y` fixing the frame of `D` off `S` preserves agreement on
`S`. -/
theorem mul_left {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g)
    {Y : adelicUnitaryGroup E s}
    (hY : Y ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S)) :
    AgreesOnCut D hS (Y * X) (Y * g) :=
  .mul ⟨rfl, hY⟩ hX

/-- Left multiplication by a line shift `n_u(a)` preserves agreement on `S`: the line shifts fix the
frame of `D`. -/
theorem adelicLineShift_mul {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g)
    {j : Eˣ} (hj : star (j : E) = -j) (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    AgreesOnCut D hS (D.adelicLineShift hj u a * X) (D.adelicLineShift hj u a * g) :=
  hX.mul_left (by rw [adelicLineShift_def]; exact D.adelicUnipotent_mem_frameStabilizer hj _ _ _)

/-- If `X` agrees with `g` on `S` and the finite component of `g` acts on the finite frame `k` of
`D` by `γ`, that is `g_f k = k γ`, then the finite component of `X` acts on it by `γ` at the places
of `S` and by `1` elsewhere. -/
theorem finitePart_mul_k {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g)
    {γ : Matrix p p 𝔸ᶠ[E]}
    (hg : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * γ) :
    ((adelicUnitaryGroup.finitePart E s X : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        D.finiteSplitting.k =
      D.finiteSplitting.k * (FiniteAdeleRing.indicatorOne (K := E) S • γ +
        (1 - FiniteAdeleRing.indicatorOne (K := E) S) • 1) := by
  set e := FiniteAdeleRing.indicatorOne (K := E) S with he_def
  have he : IsIdempotentElem e := FiniteAdeleRing.isIdempotentElem_indicatorOne S
  -- at `S` the finite component of `X` is that of `g`
  have h_cut : e • ((adelicUnitaryGroup.finitePart E s X : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) =
      e • ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
    have h := congrArg (fun Y ↦ e • (((adelicUnitaryGroup.finitePart E s Y : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E]))) hX.cut_eq
    simp only [adelicUnitaryGroup.finitePart_cut, finiteAdelicUnitaryGroup.val_cut,
      ← he_def] at h
    simpa only [smul_add, smul_smul, he.eq,
      show e * (1 - e) = 0 by rw [mul_sub, mul_one, he.eq, sub_self], zero_smul, add_zero] using h
  -- off `S` it fixes `k`
  have h_off := (D.mem_frameStabilizer_iff_smul_mul_eq.1 hX.mem_frameStabilizer).2
  calc _ = e • (((adelicUnitaryGroup.finitePart E s X : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          D.finiteSplitting.k) + (1 - e) • (((adelicUnitaryGroup.finitePart E s X :
            GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k) := by
        rw [← add_smul, add_sub_cancel, one_smul]
    _ = e • (D.finiteSplitting.k * γ) + (1 - e) • D.finiteSplitting.k := by
        rw [← Matrix.smul_mul, h_cut, Matrix.smul_mul, hg]
        congr 1
        simpa only [adelicUnitaryGroup.coe_finitePart, ← he_def] using h_off
    _ = _ := by rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

end AgreesOnCut

end IsotropicSplitting

end TauCeti
