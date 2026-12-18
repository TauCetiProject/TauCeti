/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IntegralFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum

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

## Main definitions

* `TauCeti.IsotropicSplitting.adaptedFrame`: the integral frame over `O` of a base-adapted
  splitting, read through `π`.

## Main results

* `TauCeti.ReadsAt.setIntegral_addChar_mul`: `∫_O ψ_F(t w) dμ(w)` is `1` if `t ∈ O` and `0`
  otherwise.
* `TauCeti.ReadsAt.mem_integralAdeles_iff`: a finite adele `z` is integral exactly when it is
  integral outside `A ∪ conj A`, and `π (star z)` and `π z` lie in `O`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.apply_localDatum_homSource`: the slice of a local
  datum standard in the adapted frame.

## References

Ported from `New.Exchange.adaptedFrame`, `New.Exchange.ReadsAt.setIntegral_psi_mul`,
`New.Exchange.ReadsAt.mem_Ô_iff` and `New.Exchange.ReadsAt.homSlice_localDatum` in
`src/Lib/Weil/MixedModel/Slices.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean). The source
states the result for the slices of the theta functional and the fixed volume on a semilocal
field; here `T` is any family with the mixed law of the induced splitting, and `μ` any left
invariant measure with `μ O = 1`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace ReadsAt

section Orthogonality

variable {R K F : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring F] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
  [MeasurableAdd F] {O : Subring F} {A : Set (HeightOneSpectrum R)}
  {π : FiniteAdeleRing R K →+* F} {ψ₀ : AddChar (FiniteAdeleRing R K) Circle}

open scoped Classical in
/-- **Orthogonality of characters on `O`.** If `Ô` is self-dual for `ψ₀`, and `μ` is a left
invariant measure on `F` with `μ O = 1`, then `∫_O ψ_F(t w) dμ(w)` is `1` if `t ∈ O` and `0`
otherwise, for the character `ψ_F = ψ₀ ∘ σ` of `F`. -/
theorem setIntegral_addChar_mul (h : ReadsAt O A π)
    (hψ₀ : ∀ z, (∀ u ∈ integralAdeles R K, ψ₀ (z * u) = 1) ↔ z ∈ integralAdeles R K)
    (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O = 1) (t : F) :
    ∫ w in (O : Set F), (h.addChar ψ₀ (t * w) : ℂ) ∂μ = if t ∈ O then 1 else 0 := by
  have hO : MeasurableSet (O : Set F) := h.isOpen.measurableSet
  split_ifs with ht
  · -- The character is trivial on `t O`, so the integral is the mass of `O`.
    rw [setIntegral_congr_fun hO (g := fun _ ↦ (1 : ℂ)) fun w hw ↦ by
        rw [(h.forall_addChar_mul_eq_one_iff ψ₀ hψ₀ t).2 ht w hw, Circle.coe_one],
      setIntegral_const, measureReal_def, hμ, ENNReal.toReal_one, Complex.real_smul,
      Complex.ofReal_one, mul_one]
  · -- Translating by `s ∈ O` with `ψ_F(t s) ≠ 1` multiplies the integral by `ψ_F(t s)`.
    obtain ⟨s, hs, hψs⟩ : ∃ s ∈ O, h.addChar ψ₀ (t * s) ≠ 1 := by
      by_contra! h_all
      exact ht ((h.forall_addChar_mul_eq_one_iff ψ₀ hψ₀ t).1 h_all)
    set I := ∫ w in (O : Set F), (h.addChar ψ₀ (t * w) : ℂ) ∂μ
    set g : F → ℂ := (O : Set F).indicator fun w ↦ (h.addChar ψ₀ (t * w) : ℂ)
    have hg : I = ∫ w, g w ∂μ := (integral_indicator hO).symm
    have hI : I = h.addChar ψ₀ (t * s) * I := calc
      I = ∫ w, g (s + w) ∂μ := by rw [hg, integral_add_left_eq_self]
      _ = ∫ w, (h.addChar ψ₀ (t * s) : ℂ) * g w ∂μ := by
        congr 1 with w
        by_cases hw : w ∈ O
        · simp [g, hw, O.add_mem hs hw, mul_add, AddChar.map_add_eq_mul]
        · simp [g, hw, add_mem_cancel_left hs]
      _ = h.addChar ψ₀ (t * s) * I := by rw [integral_const_mul, hg]
    have h_zero : (1 - (h.addChar ψ₀ (t * s) : ℂ)) * I = 0 := by
      rw [sub_mul, one_mul, ← hI, sub_self]
    refine (mul_eq_zero.1 h_zero).resolve_left fun h1 ↦ hψs ?_
    exact Circle.ext (by rw [Circle.coe_one]; exact (sub_eq_zero.1 h1).symm)

end Orthogonality

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

omit [IsCMField E] in
/-- `π` maps integral finite adeles into `O`. -/
theorem map_mem_of_mem (h : ReadsAt O A π) {x : 𝔸ᶠ[E]} (hx : x ∈ integralAdeles (𝓞 E) E) :
    π x ∈ O :=
  (h.mem_iff x).2 (mul_mem (indicatorOne_mem_integralAdeles A) hx)

/-- **Integrality read in three parts**: a finite adele `z` is integral exactly when it is integral
at every place outside `A ∪ conj A`, and `π (star z)` and `π z` lie in `O`. -/
theorem mem_integralAdeles_iff (h : ReadsAt O A π) (z : 𝔸ᶠ[E]) :
    z ∈ integralAdeles (𝓞 E) E ↔
      (∀ v ∈ (A ∪ conjPlace ⁻¹' A)ᶜ, z v ∈ v.adicCompletionIntegers E) ∧ π (star z) ∈ O ∧
        π z ∈ O := by
  have h_star : π (star z) ∈ O ↔ ∀ v ∈ conjPlace ⁻¹' A, z v ∈ v.adicCompletionIntegers E := by
    rw [h.mem_iff, ← IsCMField.star_mem_integralAdeles_iff, star_mul, star_star, star_indicatorOne,
      mul_comm, indicatorOne_mul_mem_integralAdeles_iff]
  rw [h_star, h.mem_iff, indicatorOne_mul_mem_integralAdeles_iff, mem_integralAdeles]
  refine ⟨fun hz ↦ ⟨fun v _ ↦ hz v, fun v _ ↦ hz v, fun v _ ↦ hz v⟩, ?_⟩
  rintro ⟨h_off, h_conj, h_on⟩ v
  by_cases hv : v ∈ A ∪ conjPlace ⁻¹' A
  · exact hv.elim (h_on v) (h_conj v)
  · exact h_off v hv

end ReadsAt

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
  {F : Type*} [CommRing F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

/-! ### The adapted frame -/

section AdaptedFrame

variable (hD : IsBaseAdapted V V₀ D) (h : ReadsAt O A π)

include hD in
/-- The finite frames `x⁻¹ k`, `x⁻¹ ι x₀` and `x⁻¹ l` of a base-adapted splitting are integral. -/
private theorem finiteSplitting_mem_integralAdeles (i : n) :
    (∀ j, D.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E) ∧
      (∀ j, D.finiteSplitting.ι i j ∈ integralAdeles (𝓞 E) E) ∧
        ∀ j, D.finiteSplitting.l i j ∈ integralAdeles (𝓞 E) E := by
  have h_mem := (isBaseAdapted_iff.1 hD).mem_integralAdeles i
  rw [adelicFrames_snd_eq_fromCols_finiteSplitting] at h_mem
  exact ⟨fun j ↦ h_mem (.inl (.inr j)), fun j ↦ h_mem (.inr j), fun j ↦ h_mem (.inl (.inl j))⟩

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
    obtain ⟨hk, hι, hl⟩ := finiteSplitting_mem_integralAdeles hD i
    rcases j with j | j | j
    · exact h.map_mem_of_mem (hk j)
    · exact h.map_mem_of_mem (hι j)
    · exact h.map_mem_of_mem (hl j)
  mem_Q i j := by
    -- The coordinates of a splitting of `1` over `1` are the conjugate transposed frames.
    obtain ⟨hk, hι, hl⟩ := finiteSplitting_mem_integralAdeles hD j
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
    have hQP : fromRows D.finiteSplitting.kCoord
        (fromRows D.finiteSplitting.ιCoord D.finiteSplitting.lCoord) *
          fromCols D.finiteSplitting.k (fromCols D.finiteSplitting.ι D.finiteSplitting.l) = 1 := by
      simp only [fromRows_mul, mul_fromCols, kCoord_mul_k, kCoord_mul_ι,
        kCoord_mul_l, ιCoord_mul_k, ιCoord_mul_ι, ιCoord_mul_l, lCoord_mul_k, lCoord_mul_ι,
        lCoord_mul_l]
      ext (i | i | i) (j | j | j) <;> simp [Matrix.one_apply]
    rw [← fromCols_map, ← fromCols_map, ← fromRows_map, ← fromRows_map, ← Matrix.map_mul, hQP,
      Matrix.map_one _ (map_zero π) (map_one π)]

@[simp] theorem adaptedFrame_K : (adaptedFrame hD h).K = D.finiteSplitting.k.map π := (rfl)
@[simp] theorem adaptedFrame_I : (adaptedFrame hD h).I = D.finiteSplitting.ι.map π := (rfl)
@[simp] theorem adaptedFrame_L : (adaptedFrame hD h).L = D.finiteSplitting.l.map π := (rfl)

@[simp] theorem adaptedFrame_dualK :
    (adaptedFrame hD h).dualK = D.finiteSplitting.kCoord.map π := (rfl)

@[simp] theorem adaptedFrame_dualI :
    (adaptedFrame hD h).dualI = D.finiteSplitting.ιCoord.map π := (rfl)

@[simp] theorem adaptedFrame_dualL :
    (adaptedFrame hD h).dualL = D.finiteSplitting.lCoord.map π := (rfl)

end AdaptedFrame

/-! ### The frames of the induced splitting read through `π` -/

omit [TopologicalSpace F] in
variable (D) in
/-- The finite frames of the induced splitting of `Hom(V, U)`, seen from `1`, scaled by
`(x_U*)⁻¹ ⊗ 1` and read through `π`, take `(z, w, y)` to the `n′ × n` matrix
`z kCoord + y ιCoord + w lCoord` of the coordinates of the finite frames of `D`. -/
theorem adelicFramesAt_homSource_one_homScaling_snd_map_mulVec (U : FramedHermitianSpace E s')
    (z w : n' × p → F) (y : n' × n₀ → F) :
    ((D.homSource U).adelicFramesAt 1 (U.homScaling p)).2.map π *ᵥ Sum.elim (Sum.elim z w) y =
      fun q ↦ (of (fun i c ↦ z (i, c)) * D.finiteSplitting.kCoord.map π +
        of (fun i d ↦ y (i, d)) * D.finiteSplitting.ιCoord.map π +
          of (fun i c ↦ w (i, c)) * D.finiteSplitting.lCoord.map π) q.1 q.2 := by
  rw [adelicFramesAt_homSource_one_homScaling]
  ext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.mul_apply, apply_ite π]
  simp only [mul_comm (π _)]
  abel

/-! ### The slice of a standard local datum -/

variable {Φ : CMType E} (W : WeilData Φ) [IsTopologicalRing F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddLeftInvariant]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {U : FramedHermitianSpace E s'}
  {T : ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s₀)}

include h₄ h₇ in
open scoped Classical in
/-- **The slice of a local datum standard in the adapted frame.** Let `D` be base-adapted, `T`
have the mixed law of the induced splitting of `Hom(V, U)` over `Hom(V₀, U)`, `T_0 ≠ 0`, and
`T_0 vac = c vac₀`. Let `π` read `A`, with `A` disjoint from its conjugate, and `μ` be a left
invariant measure on `F` with `μ O = 1`. If `Ψ` agrees with the standard datum of `G` for the
adapted frame on the matrices `X` with `X K = π z`, and `Ψ₀ y = G(π z | y)` on integral `y` and
`0` elsewhere, then `T_{(t⁻¹)* κ(a, z)}(v ⊗ (Ψ ∘ π)·vac)` is `c` times the local datum
`v[a] ⊗ (Ψ₀ ∘ π)·vac₀` if `z` is integral, and `0` otherwise; here `t = (x_U*)⁻¹ ⊗ 1` and `v[a]` is
the value of `v` at `a` in the real mixed model of the induced splitting. -/
theorem IsBaseAdapted.apply_localDatum_homSource [DecidableEq (InfinitePlace E)]
    (hD : IsBaseAdapted V V₀ D) (hT : (D.homSource U).IsMixedLaw W T) (hT0 : T 0 ≠ 0)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (hμ : μ O = 1) {c : ℂ} (hcD : T 0 (W.dataVacuum (pairSigns s' s)) = c • W.dataVacuum _)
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
    rw [integral_mul_const, h.setIntegral_addChar_mul W.forall_selfDualAddChar_mul_eq_one_iff μ hμ,
      ite_zero_mul_ite_zero, mul_one]
  simp only [h_int, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  simp only [mem_integralBox_iff_forall_mem, h.mem_integralAdeles_iff, forall_and]

end IsotropicSplitting

end TauCeti
