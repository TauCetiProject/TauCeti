/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IntegralFrame
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ReadsAt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Target.Adapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic

/-!
# Slices of local data standard in an integral frame

Let `D = (k, l, ι)` be a base-adapted isotropic splitting of `V` over `V₀` along `p`, so that its
finite adelic frames `(x⁻¹ k, x⁻¹ ι x₀, x⁻¹ l)` are integral, let `π : 𝔸_f → F` read a set `A` of
finite places disjoint from its conjugate (`TauCeti.ReadsAt O A π`), and let `U` be a framed
hermitian space on `n′`. Read through `π`, the finite frames of `D` and their coordinates form an
integral frame over `O` (`TauCeti.IsotropicSplitting.adaptedFrame`).

The induced splitting of `Hom(V, U)` over `Hom(V₀, U)` is adapted at `1` to `t = (x_U*)⁻¹ ⊗ 1`
(`TauCeti.IsotropicSplitting.isAdapted_homSource`). If the function `Ψ` on `n′ × n` matrices over
`F` agrees with the standard datum of `G` for the adapted frame on the matrices `X` with
`X K = π z`, then the slice of the local datum `v ⊗ ((Ψ ∘ π)·vac)` at the point `κ(a, z)` is `c`
times the local datum of the real slice `v[a]` and of `y ↦ G(π z | y)` on integral `y`, where `c`
is the vacuum constant of the slices if `z` is integral and `0` otherwise. The integrals over the
frame variable are evaluated by orthogonality of characters on `O`
(`TauCeti.ReadsAt.setIntegral_addChar_mul`).

For a multiplicative character `χ` of `O` and an integral `n′ × n₀` matrix `r`, the function
`M ↦ χ⁻¹(det (r Iᵀ Mᵀ))` on integral `M`, extended by zero, is the standard column datum of `r Iᵀ`
read on transposes (`Subring.standardColDatum`), for the block `I` of the adapted frame. It depends
on `M` only through `M I`, so its slices are the local data of the standard column datum of `r`.
When the datum is read through `π ∘ conj`, the matrix `r Iᵀ` is `r I^∨` for the dual rows `I^∨` of
the adapted frame read through `π`.

## Main definitions

* `TauCeti.IsotropicSplitting.adaptedFrame`: the integral frame over `O` of a base-adapted
  splitting, read through `π`.

## Main results

* `TauCeti.IsotropicSplitting.adaptedFrame_dualI_eq_transpose`: the dual rows `I^∨` of the adapted
  frame read through `π` are the transpose of the block `I` read through `π ∘ conj`.
* `TauCeti.IsotropicSplitting.adaptedFrame_dualL_eq_transpose`: likewise for `L^∨` and the block
  `K`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.apply_localDatum_homSource`: the slice of a local
  datum standard in the adapted frame.
* `TauCeti.IsotropicSplitting.sliceDatum_zero_apply_eq_of_integral`: the slice at `0` of a
  function that is constant on the integral frame variable and zero off it.
* `TauCeti.IsotropicSplitting.sliceDatum_homTarget_zero_apply`: the slice at `0` of the induced
  splitting of maps into a split space, on a function supported on the integral coordinates along
  the frame `K` of the adapted frame.
* `TauCeti.IsotropicSplitting.sliceDatum_homSource_zero_apply`: the slice at `0` of the induced
  splitting of maps out of a split space, on a function supported on the integral coordinates
  along the dual frame `L^∨` of the adapted frame.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.apply_localDatum_homSource_standardColDatum`: the
  slice of the local datum of the standard column datum of `r Iᵀ`.

## References

Ported from `New.Exchange.adaptedFrame` and `New.Exchange.ReadsAt.homSlice_localDatum` in
`src/Lib/Weil/MixedModel/Slices.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean). The source
states the result for the slices of the theta functional and the fixed volume on a semilocal
field; here `T` is any family with the mixed law of the induced splitting, and the integrals over
`O` are taken against the Haar measure on `F` giving `O` mass one, which exists since `O` is
compact (`TauCeti.ReadsAt.isCompact`). The transposition of the frames read through `π` and
`π ∘ conj` and the slices of standard column data are adapted from
`New.Exchange.homSlice_localDatum_stdColDatum` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of the same repository and commit, stated there
for the slices of the theta functional along one hyperbolic plane, at the ramified places of a
split tame character; here `T` is any family with the mixed law, the splitting has any rank, and
`π` reads any set of places disjoint from its conjugate.

The zero slice of the splitting of `Hom(S, T′)` induced by a splitting `X` of `T′`
(`TauCeti.IsotropicSplitting.sliceDatum_homTarget_zero_apply`) is the outer integral over the
frame variable in the second slice of `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of the same repository and commit, which there is
one integral over the frame of the composite splitting `New.Exchange.lineTermSplitting`; the zero
slice of the splitting of `Hom(V, T)` induced by `D`
(`TauCeti.IsotropicSplitting.sliceDatum_homSource_zero_apply`) is the same step for the dual term.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
  {A : Set (HeightOneSpectrum (𝓞 E))}

section Ring

variable {F : Type*} [Ring F] [TopologicalSpace F] {O : Subring F} {π : 𝔸ᶠ[E] →+* F}

/-! ### The adapted frame -/

section AdaptedFrame

variable (hD : IsBaseAdapted V V₀ D) (h : ReadsAt O A π)

/-- The **adapted frame** of a base-adapted splitting `D`, read through `π`: the images under `π`
of the finite frames `K = x⁻¹ k`, `I = x⁻¹ ι x₀`, `L = x⁻¹ l` and of their coordinates
`kCoord x`, `x₀⁻¹ ιCoord x`, `lCoord x`, an integral frame over `O`. -/
def adaptedFrame : IntegralFrame O n n₀ p where
  K := D.finiteSplitting.k.map π
  I := D.finiteSplitting.ι.map π
  L := D.finiteSplitting.l.map π
  dualK := D.finiteSplitting.kCoord.map π
  dualI := D.finiteSplitting.ιCoord.map π
  dualL := D.finiteSplitting.lCoord.map π
  mem_P i j := by
    obtain ⟨hk, hι, hl⟩ := hD.finiteSplitting_mem_integralAdeles i
    rcases j with j | j | j
    · exact h.map_mem_of_mem (hk j)
    · exact h.map_mem_of_mem (hι j)
    · exact h.map_mem_of_mem (hl j)
  mem_Q i j := by
    -- The coordinates of a splitting of `1` over `1` are the conjugate transposed frames.
    obtain ⟨hk, hι, hl⟩ := hD.finiteSplitting_mem_integralAdeles j
    rcases i with i | i | i
    all_goals simp only [fromRows_apply_inl, fromRows_apply_inr, map_apply, kCoord_def, lCoord_def,
      ιCoord_def, inv_one, Matrix.one_mul, Matrix.mul_one, conjTranspose_apply]
    · exact h.map_mem_of_mem (IsCMField.star_mem_integralAdeles_iff.2 (hl i))
    · exact h.map_mem_of_mem (IsCMField.star_mem_integralAdeles_iff.2 (hι i))
    · exact h.map_mem_of_mem (IsCMField.star_mem_integralAdeles_iff.2 (hk i))
  P_mul_Q := by
    rw [← fromCols_map, ← fromCols_map, ← fromRows_map, ← fromRows_map, ← Matrix.map_mul,
      fromCols_mul_fromRows, fromCols_mul_fromRows, ← add_assoc,
      k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord, Matrix.map_one _ (map_zero π) (map_one π)]
  Q_mul_P := by
    rw [← fromCols_map, ← fromCols_map, ← fromRows_map, ← fromRows_map, ← Matrix.map_mul,
      fromRows_coord_mul_fromCols_frame, Matrix.map_one _ (map_zero π) (map_one π)]

@[simp] theorem adaptedFrame_K : (adaptedFrame hD h).K = D.finiteSplitting.k.map π := (rfl)
@[simp] theorem adaptedFrame_I : (adaptedFrame hD h).I = D.finiteSplitting.ι.map π := (rfl)
@[simp] theorem adaptedFrame_L : (adaptedFrame hD h).L = D.finiteSplitting.l.map π := (rfl)

@[simp] theorem adaptedFrame_dualK :
    (adaptedFrame hD h).dualK = D.finiteSplitting.kCoord.map π := (rfl)

@[simp] theorem adaptedFrame_dualI :
    (adaptedFrame hD h).dualI = D.finiteSplitting.ιCoord.map π := (rfl)

@[simp] theorem adaptedFrame_dualL :
    (adaptedFrame hD h).dualL = D.finiteSplitting.lCoord.map π := (rfl)

/-- The entries of the dual frame `L^∨` of the adapted frame are the conjugates of those of the
finite frame `k`, read through `π`. -/
theorem adaptedFrame_dualL_apply (c : p) (i : n) :
    (adaptedFrame hD h).dualL c i = π (star (D.finiteSplitting.k i c)) := by
  rw [adaptedFrame_dualL, Matrix.map_apply, lCoord_def, Matrix.mul_one, conjTranspose_apply]

/-- The entries of the frame `K` of the adapted frame are the conjugates of those of the finite
coordinate `lCoord`, read through `π`. -/
theorem map_star_finiteSplitting_lCoord (c : p) (i : n) :
    π (star (D.finiteSplitting.lCoord c i)) = (adaptedFrame hD h).K i c := by
  rw [lCoord_def, Matrix.mul_one, conjTranspose_apply, star_star, adaptedFrame_K, map_apply]

/-- The dual rows `I^∨` of the adapted frame read through `π` are the transpose of the block `I` of
the adapted frame read through `π ∘ conj`: both are read from `x⁻¹ ι x₀`, whose coordinates are its
conjugate transpose. -/
theorem adaptedFrame_dualI_eq_transpose :
    (adaptedFrame hD h).dualI = (adaptedFrame hD h.comp_star).Iᵀ := by
  ext i j
  simp only [adaptedFrame_dualI, adaptedFrame_I, map_apply, transpose_apply, RingHom.comp_apply,
    starRingEnd_apply, ιCoord_def, inv_one, Matrix.one_mul, Matrix.mul_one]
  rw [← conjTranspose_apply]

/-- The dual rows `L^∨` of the adapted frame read through `π` are the transpose of the block `K` of
the adapted frame read through `π ∘ conj`: both are read from `x⁻¹ k`, whose dual coordinates are
its conjugate transpose. -/
theorem adaptedFrame_dualL_eq_transpose :
    (adaptedFrame hD h).dualL = (adaptedFrame hD h.comp_star).Kᵀ := by
  ext i j
  simp only [adaptedFrame_dualL, adaptedFrame_K, map_apply, transpose_apply, RingHom.comp_apply,
    starRingEnd_apply, lCoord_def, Matrix.mul_one]
  rw [← conjTranspose_apply]

end AdaptedFrame

/-! ### The zero slice of a function constant on the integral frame variable -/

open scoped Classical in
/-- **The zero slice of a function constant on the integral frame variable.** Let `π` read `A`.
If a function `Ψ` on `𝔸_fⁿ` takes at the finite frame vector `F_f(0, w, y)` of `D`, seen from `g`
and scaled by `t`, the value `c` when `π ∘ w` is integral and `0` otherwise, then the slice of `Ψ`
at `0` takes the value `c` at `y`. -/
theorem sliceDatum_zero_apply_eq_of_integral {Φ : CMType E} (W : WeilData Φ)
    {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (h : ReadsAt O A π) {Ψ : (n → 𝔸ᶠ[E]) → ℂ} {y : n₀ → 𝔸ᶠ[E]} {c : ℂ}
    (hΨ : ∀ w, Ψ (D.finFrameVector g t 0 y w) = if ∀ i, π (w i) ∈ O then c else 0) :
    D.sliceDatum g t W A Ψ 0 y = c := by
  have := h.isTopologicalRing
  have := h.secondCountableTopology
  borelize F
  -- Integrate against an additive Haar measure giving `O` mass one.
  obtain ⟨μ, _, hμ⟩ := h.exists_isAddHaarMeasure_eq_one
  have := h.sigmaFinite μ (by rw [hμ]; exact ENNReal.one_ne_top)
  set B : Set (p → F) := Set.univ.pi fun _ ↦ (O : Set F)
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ h.isOpen.measurableSet
  rw [sliceDatum_apply_eq_integral_of_comp W μ h hμ (G := B.indicator fun _ ↦ c)
    (measurable_const.indicator hB) 0 y fun w ↦ by simp [hΨ, Set.indicator_apply, B]]
  simp only [Pi.zero_apply, star_zero, map_zero, zero_mul, AddChar.map_zero_eq_one,
    Circle.coe_one, Finset.prod_const_one, one_mul]
  rw [integral_indicator hB, setIntegral_const, measureReal_def, Measure.pi_pi]
  simp [hμ]

/-! ### The zero slice of maps into a split space -/

section Target

variable {m m' q : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype q]
  [DecidableEq q] {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {T : FramedHermitianSpace E t} {T' : FramedHermitianSpace E t'}
  {X : IsotropicSplitting T'.gram T.gram q} (hX : IsBaseAdapted T' T X) (h : ReadsAt O A π)
  {Φ : CMType E} (W : WeilData Φ)

open scoped Classical in
/-- **The zero slice of maps into a split space, on a function supported on integral frame
coordinates.** Let `X` split `T′` over `T`, base-adapted, with adapted frame `(K | I | L)` read
through `π`. If a function `Ψ` on the `m′ × n` adelic matrices takes the value `Ψ₀(Y)` at every
`y′` read through `π` as `K r + I Y` with `r` integral, and `0` at those with `r` not integral, then
the slice at `0` of the induced splitting of `Hom(S, T′)` over `Hom(S, T)`, seen from `1` and
scaled by `1 ⊗ (x_S*)ᵀ`, sends `Ψ` to the function `y ↦ Ψ₀(π ∘ y)`. -/
theorem sliceDatum_homTarget_zero_apply (Ψ : (m' × n → 𝔸ᶠ[E]) → ℂ) (Ψ₀ : Matrix m n F → ℂ)
    (hΨ : ∀ (r : q × n → F) (Y : Matrix m n F) (y' : m' × n → 𝔸ᶠ[E]),
      π ∘ y' = (fun i ↦ ((adaptedFrame hX h).K * of (fun c j ↦ r (c, j)) +
        (adaptedFrame hX h).I * Y : Matrix m' n F) i.1 i.2) →
      Ψ y' = if ∀ j, r j ∈ O then Ψ₀ Y else 0)
    (y : m × n → 𝔸ᶠ[E]) :
    (X.homTarget S).sliceDatum 1 (S.homTargetScaling q) W A Ψ 0 y =
      Ψ₀ (of fun i j ↦ π (y (i, j))) := by
  refine sliceDatum_zero_apply_eq_of_integral W h fun w ↦ ?_
  rw [hΨ (π ∘ w) (of fun i j ↦ π (y (i, j))) _ ?_]
  · rfl
  ext i
  rw [Function.comp_apply, finFrameVector_def, RingHom.map_mulVec, Sum.comp_elim, Sum.comp_elim,
    adelicFramesAt_homTarget_one_homTargetScaling_snd_map_mulVec]
  simp [adaptedFrame_K, adaptedFrame_I, Matrix.mul_apply]

end Target

/-! ### The zero slice of maps out of a split space -/

section Source

variable {m : Type*} [Fintype m] [DecidableEq m] {t : m → ℤˣ} {T : FramedHermitianSpace E t}
  (hD : IsBaseAdapted V V₀ D) (h : ReadsAt O A π) {Φ : CMType E} (W : WeilData Φ)

open scoped Classical in
/-- **The zero slice of maps out of a split space, on a function supported on integral frame
coordinates.** Let `D` split `V` over `V₀`, base-adapted, with adapted frame `(K | I | L)` and
dual frame `(K^∨; I^∨; L^∨)` read through `π`. If a function `Ψ` on the `m × n` adelic matrices
takes the value `Ψ₀(Y)` at every `y′` read through `π` as `Y I^∨ + Z L^∨` with `Z` integral, and
`0` at those with `Z` not integral, then the slice at `0` of the induced splitting of `Hom(V, T)`
over `Hom(V₀, T)`, seen from `1` and scaled by `(x_T*)⁻¹ ⊗ 1`, sends `Ψ` to the function
`y ↦ Ψ₀(π ∘ y)`. -/
theorem sliceDatum_homSource_zero_apply (Ψ : (m × n → 𝔸ᶠ[E]) → ℂ) (Ψ₀ : Matrix m n₀ F → ℂ)
    (hΨ : ∀ (Z : m × p → F) (Y : Matrix m n₀ F) (y' : m × n → 𝔸ᶠ[E]),
      π ∘ y' = (fun i ↦ (Y * (adaptedFrame hD h).dualI +
        of (fun i c ↦ Z (i, c)) * (adaptedFrame hD h).dualL : Matrix m n F) i.1 i.2) →
      Ψ y' = if ∀ j, Z j ∈ O then Ψ₀ Y else 0)
    (y : m × n₀ → 𝔸ᶠ[E]) :
    (D.homSource T).sliceDatum 1 (T.homScaling p) W A Ψ 0 y =
      Ψ₀ (of fun i j ↦ π (y (i, j))) := by
  -- `F` is commutative, since `π` reads `A`.
  let : CommRing F := { ‹Ring F› with mul_comm := fun a b ↦ (h.commute a b).eq }
  refine sliceDatum_zero_apply_eq_of_integral W h fun w ↦ ?_
  rw [hΨ (π ∘ w) (of fun i j ↦ π (y (i, j))) _ ?_]
  · rfl
  ext i
  rw [Function.comp_apply, finFrameVector_def, RingHom.map_mulVec, Sum.comp_elim, Sum.comp_elim,
    adelicFramesAt_homSource_one_homScaling_snd_map_mulVec]
  simp [adaptedFrame_dualI, adaptedFrame_dualL, Matrix.mul_apply]

end Source

/-! ### The slice of a standard local datum -/

variable {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {U : FramedHermitianSpace E s'}
  {T : ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s₀)}

include h₄ h₇ in
open scoped Classical in
/-- **The slice of a local datum standard in the adapted frame.** Let `D` be base-adapted, `T`
have the mixed law of the induced splitting of `Hom(V, U)` over `Hom(V₀, U)`, `T_0 ≠ 0`, and
`T_0 vac = c vac₀`. Let `π` read `A`, with `A` disjoint from its conjugate. If `Ψ` agrees with
the standard datum of `G` for the adapted frame on the matrices `X` with `X K = π z`, and
`Ψ₀ y = G(π z | y)` on integral `y` and `0` elsewhere, then `T_{(t⁻¹)* κ(a, z)}(v ⊗ (Ψ ∘ π)·vac)`
is `c` times the local datum `v[a] ⊗ (Ψ₀ ∘ π)·vac₀` if `z` is integral, and `0` otherwise; here
`t = (x_U*)⁻¹ ⊗ 1` and `v[a]` is the value of `v` at `a` in the real mixed model of the induced
splitting. -/
theorem IsBaseAdapted.apply_localDatum_homSource [DecidableEq (InfinitePlace E)]
    (hD : IsBaseAdapted V V₀ D) (hT : (D.homSource U).IsMixedLaw W T) (hT0 : T 0 ≠ 0)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    {c : ℂ} (hcD : T 0 (W.dataVacuum (pairSigns s' s)) = c • W.dataVacuum _)
    (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
    (Ψ₀ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ)
    (G : Matrix n' (p ⊕ n₀) F → ℂ) (a : InfinitePlace E × (n' × p) → ℂ) (z : n' × p → 𝔸ᶠ[E])
    (h_std : ∀ X : Matrix n' n F, X * (adaptedFrame hD h).K = of (fun i c ↦ π (z (i, c))) →
      Ψ.val (fun q ↦ X q.1 q.2) = (adaptedFrame hD h).stdDatum G X)
    (hΨ₀ : ∀ y, Ψ₀.val y = if ∀ q, y q ∈ O then
      G (fromCols (of fun i c ↦ π (z (i, c))) (of fun i d ↦ y (i, d))) else 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    T ((adelicInvStar (U.homScaling p)).adelicMulVec (W.coordEquiv (a, z)))
        (W.localDatum _ hc h Ψ v) =
      (if ∀ q, z q ∈ integralAdeles (𝓞 E) E then c else 0) •
        W.localDatum _ hc h Ψ₀
          (((isAdapted_homSource D U hD).mixedModel W h₄ h₇ hT hT0).slice a v) := by
  have := h.isTopologicalRing
  let : CommRing F := { ‹Ring F› with mul_comm := fun a b ↦ (h.commute a b).eq }
  borelize F
  -- Integrate against an additive Haar measure giving `O` mass one.
  obtain ⟨μ, _, hμ⟩ := h.exists_isAddHaarMeasure_eq_one
  set Z : Matrix n' p F := of fun i c ↦ π (z (i, c))
  set fr := adaptedFrame hD h
  let f : n' × p → F → ℂ := fun q _ ↦ if π (z q) ∈ O then 1 else 0
  -- In the adapted frame, `Ψ` factors as indicators of `O` in the frame variable times `Ψ₀`.
  have h_prod (y : n' × n₀ → F) (w : n' × p → F) :
      Ψ.val (((D.homSource U).adelicFramesAt 1 (U.homScaling p)).2.map π *ᵥ
          Sum.elim (Sum.elim (π ∘ z) w) y) =
        (∏ q, if w q ∈ O then f q (w q) else 0) * Ψ₀.val y := by
    set Y : Matrix n' n₀ F := of fun i d ↦ y (i, d)
    set Wm : Matrix n' p F := of fun i c ↦ w (i, c)
    have h_pt := adelicFramesAt_homSource_one_homScaling_snd_map_mulVec (π := π) D U (π ∘ z) w y
    have hXK : (Z * fr.dualK + Y * fr.dualI + Wm * fr.dualL) * fr.K = Z := by
      simp [Matrix.add_mul, Matrix.mul_assoc]
    have h_ind : (∏ q, if w q ∈ O then f q (w q) else 0) =
        if ∀ q, w q ∈ O ∧ π (z q) ∈ O then 1 else 0 := by
      simp only [f, ← ite_and, Fintype.prod_boole]
    rw [h_pt, ← adaptedFrame_dualK hD h, ← adaptedFrame_dualI hD h, ← adaptedFrame_dualL hD h]
    -- Read the frame vector as the matrix `Z K^∨ + Y I^∨ + W L^∨`; `Z`, `Y`, `Wm` are `Matrix.of`
    -- the coordinates, so this only unfolds `Matrix.of` and the `set` abbreviations.
    change Ψ.val (fun q ↦ (Z * fr.dualK + Y * fr.dualI + Wm * fr.dualL) q.1 q.2) = _
    rw [h_std _ hXK, fr.stdDatum_blocks, h_ind, hΨ₀]
    simp only [ite_zero_mul_ite_zero, one_mul]
    congr 1
    simp only [Z, Y, Wm, of_apply, Prod.forall, forall_and, eq_iff_iff]
    tauto
  have h_slice := (isAdapted_homSource D U hD).apply_dataWeilRep_localDatum W μ h₄ h₇ hT hT0 hc h
    hμ (by rwa [map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]) Ψ Ψ₀ f a z h_prod v
  rw [map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply] at h_slice
  rw [h_slice]
  congr 1
  -- Orthogonality of characters evaluates the integrals over the frame variable.
  have h_int (q : n' × p) :
      ∫ w in (O : Set F), (h.addChar W.selfDualAddChar (π (star (z q)) * w) : ℂ) * f q w ∂μ =
        if π (star (z q)) ∈ O ∧ π (z q) ∈ O then 1 else 0 := by
    rw [integral_mul_const,
      h.setIntegral_addChar_mul _ W.forall_selfDualAddChar_mul_eq_one_iff _ hμ,
      ite_zero_mul_ite_zero, mul_one]
  simp only [h_int, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  simp only [mem_integralBox_iff_forall_mem, h.mem_integralAdeles_iff, forall_and]

end Ring

/-! ### Standard column data -/

section ColumnDatum

variable {F : Type*} [CommRing F] [TopologicalSpace F] {O : Subring F} {π : 𝔸ᶠ[E] →+* F}
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {U : FramedHermitianSpace E s'}
  {T : ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s₀)}

include h₄ h₇ in
open scoped Classical in
/-- **The slice of a local datum with a standard column datum.** Let `D` be base-adapted, `T` have
the mixed law of the induced splitting of `Hom(V, U)` over `Hom(V₀, U)`, `T_0 ≠ 0`, and
`T_0 vac = c vac₀`. Let `π` read `A`, with `A` disjoint from its conjugate, let `χ` be a
multiplicative character of `O`, `r` an integral `n′ × n₀` matrix and `P` the integral matrix `Iᵀ`
for the block `I` of the adapted frame. If `Ψ(M) = χ⁻¹(det (r P Mᵀ))` and `Ψ₀(w) = χ⁻¹(det (r wᵀ))`
on integral matrices, both `0` elsewhere, then `T_{(t⁻¹)* κ(a, z)}(v ⊗ (Ψ ∘ π)·vac)` is `c` times
the local datum `v[a] ⊗ (Ψ₀ ∘ π)·vac₀` if `z` is integral, and `0` otherwise; here
`t = (x_U*)⁻¹ ⊗ 1` and `v[a]` is the value of `v` at `a` in the real mixed model of the induced
splitting. -/
theorem IsBaseAdapted.apply_localDatum_homSource_standardColDatum [DecidableEq (InfinitePlace E)]
    (hD : IsBaseAdapted V V₀ D) (hT : (D.homSource U).IsMixedLaw W T) (hT0 : T 0 ≠ 0)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    {c : ℂ} (hcD : T 0 (W.dataVacuum (pairSigns s' s)) = c • W.dataVacuum _) (χ : MulChar O ℂ)
    (r : Matrix n' n₀ O) {P : Matrix n₀ n O}
    (hP : P.map Subtype.val = (adaptedFrame hD h).Iᵀ)
    (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
    (Ψ₀ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ)
    (hΨ : ∀ M : Matrix n' n F, Ψ.val (fun q ↦ M q.1 q.2) = O.standardColDatum χ (r * P) Mᵀ)
    (hΨ₀ : ∀ w : Matrix n' n₀ F, Ψ₀.val (fun q ↦ w q.1 q.2) = O.standardColDatum χ r wᵀ)
    (a : InfinitePlace E × (n' × p) → ℂ) (z : n' × p → 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    T ((adelicInvStar (U.homScaling p)).adelicMulVec (W.coordEquiv (a, z)))
        (W.localDatum _ hc h Ψ v) =
      (if ∀ q, z q ∈ integralAdeles (𝓞 E) E then c else 0) •
        W.localDatum _ hc h Ψ₀
          (((isAdapted_homSource D U hD).mixedModel W h₄ h₇ hT hT0).slice a v) := by
  -- The datum reads only the block `M I` of `M` in the adapted frame.
  let G : Matrix n' (p ⊕ n₀) F → ℂ := fun X ↦ O.standardColDatum χ r X.toCols₂ᵀ
  refine hD.apply_localDatum_homSource W h₄ h₇ hT hT0 hc h hcD Ψ Ψ₀ G a z
    (fun M _ ↦ ?_) (fun w ↦ ?_) v
  · rw [hΨ, IntegralFrame.stdDatum_apply]
    split_ifs with hM
    · obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Matrix n n' O, M₀.map Subtype.val = Mᵀ :=
        exists_map_subtype_val_eq fun i j ↦ hM j i
      rw [← hM₀, ← O.standardColDatum_mul_left, Matrix.map_val_mul, hP, hM₀]
      simp only [G, mul_fromCols, toCols₂_fromCols, transpose_mul]
    · rw [O.standardColDatum_eq_dite]
      split_ifs with h'
      · exact absurd (fun i j ↦ h' j i) hM
      · rfl
  · have hw := hΨ₀ (of fun i d ↦ w (i, d))
    simp only [of_apply] at hw
    rw [hw]
    simp only [G, toCols₂_fromCols]
    split_ifs with hw'
    · rfl
    · rw [O.standardColDatum_eq_dite]
      split_ifs with h'
      · exact absurd (fun q : n' × n₀ ↦ h' q.2 q.1) hw'
      · rfl

end ColumnDatum

end IsotropicSplitting

end TauCeti
