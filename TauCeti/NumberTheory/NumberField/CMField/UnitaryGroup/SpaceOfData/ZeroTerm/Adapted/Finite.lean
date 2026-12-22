/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Levi
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive

/-!
# The finite zero term

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, and let
`T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, be a family of bounded maps with the mixed law of `D`, for
instance the slices, so that `T_0` is the zero term. For `g ∈ G(s)` let `v_g = ω(g_∞) e` be the
Fock vacuum `e` of the real coordinates moved by the real part of `g`. The **finite zero term** is
`Z_f f = T_0(v_g ⊗ f)` (`TauCeti.WeilData.finZeroTerm`), where `⊗` is the real insertion. For `g`
adapted to the splitting it is the finite part of `T_0`: `T_0` sends a translated pure tensor
`ϱ(y)(v ⊗ f)` to `v₀ ⊗ Z_f(ϱ(0, y_f) f)` for a real Fock vector `v₀` independent of `f`.

## Main definitions

* `TauCeti.WeilData.finZeroTerm`: the finite zero term `Z_f`.

## Main results

* `TauCeti.WeilData.finZeroTerm_apply_eq`: `Z_f f = T_0(ω(g) pr_∞ ω(g_f⁻¹) f)`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_apply_zero_dataHeisenbergRep_realIntegrated_eq`:
  for `g` adapted to `t`, `T_0(ϱ(y)(v ⊗ f)) = v₀ ⊗ Z_f(ϱ(0, y_f) f)`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.finZeroTerm_finHeisenbergOp_finFrameVector`: `Z_f`
  carries the finite translation by `ι w + k b` to the translation by `w`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.selfDualAddChar_eq_one_of_finZeroTerm_ne_zero`,
  `TauCeti.IsotropicSplitting.IsMixedLaw.exists_eq_finFrameVector_add_of_finZeroTerm_ne_zero`: if
  `Z_f(ϱ_f(y) vac) ≠ 0`, the integral vectors `k c` pair trivially with `y`, and `y` is `ι w + k b`
  plus an integral vector.
* `TauCeti.IsotropicSplitting.IsAdapted.finZeroTerm_dataVacuum_ne_zero`: for `g` adapted to `1`
  and `T_0 ≠ 0`, `Z_f(vac) ≠ 0`.
* `TauCeti.IsotropicSplitting.finZeroTerm_slice_dataWeilRep_ofFinite`: for the slices, a finite
  point `γ` mapping `k` to `k a` and acting on the core by `g₀` gives
  `Z_f(ω(γ) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) Z_f(f)`.

## Method

For `Z_f(vac) ≠ 0`: if `Z_f` does not vanish at `ϱ_f(y) vac`, the integral vectors `k c` are
periods of the vacuum that commute with `ϱ_f(y)` up to `ψ₀(c* k* y)` and fix `Z_f`, so the
component of `y` along `l` is integral after a change of frame that makes `k` primitive
(`Subring.IsValuationPair.exists_blockTriangular_mul_eq_map`), and `y` is `ι w + k b` plus an
integral vector. Then `Z_f(vac) = 0` would kill the finite part, but
`Z_f(ω(g_f) vac) = T_0(ω(g) vac)` is a nonzero multiple of the vacuum.

## Provenance

Adapted from `New.Seesaw.zeroTermFin`, `New.Seesaw.zeroTermFin_eq`,
`New.Seesaw.exists_zeroTerm_rho_integrated_eq`,
`New.Seesaw.zeroTermFin_finHeisenbergOp_finFrameVector`,
`New.Seesaw.exists_sub_orthogonal_of_zeroTermFin_ne_zero`,
`New.Seesaw.exists_eq_add_of_zeroTermFin_ne_zero` and `New.Seesaw.zeroTermFin_vacElem_ne_zero` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
fixes `T` to be the slices and `g` to be a chosen point adapted to `1`; here `T` is any family with
the mixed law and `g` any point, adapted where needed. The law under finite points of the parabolic
is added here, from `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_of_smul_kVec`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀)
  (g : adelicUnitaryGroup E s) [DecidableEq (InfinitePlace E)]

/-- The **finite zero term** `Z_f f = T_0(v_g ⊗ f)` of a family `T_ξ : 𝒮(V) → 𝒮(V₀)`, for the
Fock vacuum `v_g = ω(g_∞) e` moved by the real part of `g ∈ G(s)`. For `T` the slices of a
splitting and `g` adapted to it, this is the finite part of the zero term. -/
def finZeroTerm : W.spaceOfData s →L[ℂ] W.spaceOfData s₀ :=
  T 0 ∘L W.realIntegrated s (Fock.weilRep _
    (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) ReproducingModel.vacuum)

/-- The defining equation of `TauCeti.WeilData.finZeroTerm`: `Z_f f = T_0(v_g ⊗ f)`. -/
theorem finZeroTerm_apply (f : W.spaceOfData s) :
    W.finZeroTerm T g f = T 0 (W.realIntegrated s (Fock.weilRep _
      (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) ReproducingModel.vacuum) f) :=
  (rfl)

/-- `Z_f f = T_0(ω(g) pr_∞ ω(g_f⁻¹) f)`: the finite zero term undoes the finite part of `g`, takes
the real projection and applies `ω(g)`. -/
theorem finZeroTerm_apply_eq (f : W.spaceOfData s) :
    W.finZeroTerm T g f = T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s
      (W.dataWeilRep s h₄ h₇
        (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)⁻¹) f))) := by
  have h : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s
      (adelicUnitaryGroup.finitePart E s g)) (W.dataWeilRep s h₄ h₇
        (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)⁻¹) f) = f :=
    DFunLike.congr_fun (show W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s
      (adelicUnitaryGroup.finitePart E s g)) * W.dataWeilRep s h₄ h₇
        (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)⁻¹) = 1 by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) f
  rw [projReal_apply, dataWeilRep_realIntegrated, h, finZeroTerm_apply]

end WeilData

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} {W : WeilData Φ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  {g : adelicUnitaryGroup E s} [DecidableEq (InfinitePlace E)]

include h₄ h₇ in
/-- **The finite zero term computes the zero term on pure tensors.** Let `T` have the mixed law
of `D` and `g` be adapted to `t`. For an adelic vector `y` and a real Fock vector `v` of `V` there
is a real Fock vector `v₀` of `V₀`, independent of `f`, with
`T_0(ϱ(y)(v ⊗ f)) = v₀ ⊗ Z_f(ϱ_f(y_f) f)`. -/
theorem IsAdapted.exists_apply_zero_dataHeisenbergRep_realIntegrated_eq
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    ∃ v₀ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀), ∀ f : W.spaceOfData s,
      T 0 (W.dataHeisenbergRep s y (W.realIntegrated s v f)) =
        W.realIntegrated s₀ v₀ (W.finZeroTerm T g (W.dataHeisenbergRep s (0, y.2) f)) := by
  obtain ⟨L, -, hL⟩ := hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT
  set x := fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)
  refine ⟨L (Fock.weilRep _ x⁻¹ (ReproducingModel.heisenbergRep (W.realCoord.symm y.1) v)),
    fun f ↦ ?_⟩
  have hu : Fock.weilRep _ x (Fock.weilRep _ x⁻¹
      (ReproducingModel.heisenbergRep (W.realCoord.symm y.1) v)) =
        ReproducingModel.heisenbergRep (W.realCoord.symm y.1) v :=
    DFunLike.congr_fun (show Fock.weilRep _ x * Fock.weilRep _ x⁻¹ = 1 by
      rw [← map_mul, mul_inv_cancel, map_one]) _
  have hf : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s
      (adelicUnitaryGroup.finitePart E s g)) (W.dataWeilRep s h₄ h₇
        (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)⁻¹)
          (W.dataHeisenbergRep s (0, y.2) f)) = W.dataHeisenbergRep s (0, y.2) f :=
    DFunLike.congr_fun (show W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s
      (adelicUnitaryGroup.finitePart E s g)) * W.dataWeilRep s h₄ h₇
        (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)⁻¹) = 1 by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) _
  rw [W.finZeroTerm_apply_eq h₄ h₇, ← hL, dataWeilRep_realIntegrated, hu, hf,
    dataHeisenbergRep_realIntegrated]

include h₄ h₇ in
/-- **Translation along the frame.** For `T` with the mixed law of `D`, the finite zero term
carries the finite translation by `i w + k b` on `V` to the translation by `w` on `V₀`:
`Z_f(ϱ_f(F_f(0, w, b)) f) = ϱ_f(w) Z_f f`, where `F_f(0, w, b)` is the finite frame vector of
`D` at the point `1`. -/
theorem IsMixedLaw.finZeroTerm_finHeisenbergOp_finFrameVector (hT : D.IsMixedLaw W T)
    (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.finZeroTerm T g (W.finHeisenbergOp s (D.finFrameVector 1 1 0 w b) f) =
      W.finHeisenbergOp s₀ w (W.finZeroTerm T g f) := by
  have := hT.apply_dataWeilRep_finHeisenbergOp_finFrameVector W h₄ h₇ (g := 1) (t := 1) 0 w
    (a := 0) (b := b) (by simp) (W.realIntegrated s (Fock.weilRep _
      (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) ReproducingModel.vacuum) f)
  simpa [finZeroTerm_apply, realIntegrated_finHeisenbergOp, -finHeisenbergOp_apply,
    Prod.mk_zero_zero] using this

include h₄ h₇ in
/-- **Periods of the vacuum along `k`.** If the finite zero term does not vanish at `ϱ_f(y) vac`
and the vector `k c = F_f(0, 0, c)` of the frame `k` is integral, then `ψ₀((k c)* y) = 1`: the
integral vector `k c` fixes the vacuum, commutes with `ϱ_f(y)` up to `ψ₀((k c)* y)`, and the
finite zero term is invariant under its translation. -/
theorem IsMixedLaw.selfDualAddChar_eq_one_of_finZeroTerm_ne_zero (hT : D.IsMixedLaw W T)
    {y : n → 𝔸ᶠ[E]} (hy : W.finZeroTerm T g (W.finHeisenbergOp s y (W.dataVacuum s)) ≠ 0)
    {c : p → 𝔸ᶠ[E]} (hc : D.finFrameVector 1 1 0 0 c ∈ piIntegralAdeles (𝓞 E) E n) :
    W.selfDualAddChar (star (D.finFrameVector 1 1 0 0 c) ⬝ᵥ y) = 1 := by
  have h_swap := W.finHeisenbergOp_finHeisenbergOp_eq_smul_swap s y
    (D.finFrameVector 1 1 0 0 c) (W.dataVacuum s)
  rw [W.finHeisenbergOp_dataVacuum s hc] at h_swap
  have h_fix := congrArg (W.finZeroTerm T g) h_swap
  rw [map_smul, hT.finZeroTerm_finHeisenbergOp_finFrameVector h₄ h₇, finHeisenbergOp_zero,
    ContinuousLinearMap.id_apply] at h_fix
  by_contra h
  refine hy ((smul_eq_zero.1 (?_ : ((1 : ℂ) - W.selfDualAddChar
    (star (D.finFrameVector 1 1 0 0 c) ⬝ᵥ y)) • W.finZeroTerm T g
      (W.finHeisenbergOp s y (W.dataVacuum s)) = 0)).resolve_left ?_)
  · rw [sub_smul, one_smul, ← h_fix, sub_self]
  · exact sub_ne_zero.2 fun h' ↦ h (Circle.coe_inj.1 (h'.symm.trans Circle.coe_one.symm))

omit [DecidableEq n] [DecidableEq (InfinitePlace E)] in
/-- If `K t = Y` for `t ∈ GL_p(𝔸_f)` and an integral `Y` with an integral left inverse `M`, and
`t* a` is integral, then `a = K* l` for an integral `l`, namely `l = M* t* a`. -/
private theorem exists_mem_piIntegralAdeles_conjTranspose_mulVec_eq {K : Matrix n p 𝔸ᶠ[E]}
    {t : GL p 𝔸ᶠ[E]} {Y : Matrix n p (integralAdeles (𝓞 E) E).toSubring}
    {M : Matrix p n (integralAdeles (𝓞 E) E).toSubring} (hMY : M * Y = 1)
    (hKt : K * (t : Matrix p p 𝔸ᶠ[E]) = Y.map Subtype.val) {a : p → 𝔸ᶠ[E]}
    (hv : (t : Matrix p p 𝔸ᶠ[E])ᴴ *ᵥ a ∈ piIntegralAdeles (𝓞 E) E p) :
    ∃ l ∈ piIntegralAdeles (𝓞 E) E n, Kᴴ *ᵥ l = a := by
  refine ⟨(M.map Subtype.val)ᴴ *ᵥ ((t : Matrix p p 𝔸ᶠ[E])ᴴ *ᵥ a), ?_, ?_⟩
  · refine mem_piIntegralAdeles.2 fun k ↦ ?_
    simp only [mulVec, dotProduct, conjTranspose_apply, map_apply]
    exact sum_mem fun j _ ↦ mul_mem (IsCMField.star_mem_integralAdeles_iff.2 (M j k).property)
      (mem_piIntegralAdeles.1 hv j)
  -- `M K t = M Y = 1`, so `K* M*` inverts `t*`.
  have hMK : M.map Subtype.val * K * (t : Matrix p p 𝔸ᶠ[E]) = 1 := by
    rw [Matrix.mul_assoc, hKt]
    have h := (Matrix.map_mul (f := (integralAdeles (𝓞 E) E).toSubring.subtype) (L := M)
      (M := Y)).symm
    rw [hMY, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have h1 : (t : Matrix p p 𝔸ᶠ[E])ᴴ * (Kᴴ * (M.map Subtype.val)ᴴ) = 1 := by
    simpa [Matrix.mul_assoc, conjTranspose_mul] using congrArg conjTranspose hMK
  rw [mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.1 h1, one_mulVec]

include h₄ h₇ in
/-- If the finite zero term does not vanish at the finite translate of the vacuum by `y`, then
`y = F_f(0, w, b) + l` for some `w`, `b` and an integral `l`, where `F_f` is the finite frame
vector of `D` at the point `1`. The period `k c` of the vacuum, for `k c` integral, commutes with
`ϱ_f(y)` up to `ψ₀(c* k* y)`, and the finite zero term is invariant under it, so the component of
`y` along `l` is integral after the change of frame that makes `k` primitive. -/
theorem IsMixedLaw.exists_eq_finFrameVector_add_of_finZeroTerm_ne_zero
    (hT : D.IsMixedLaw W T) {y : n → 𝔸ᶠ[E]}
    (hy : W.finZeroTerm T g (W.finHeisenbergOp s y (W.dataVacuum s)) ≠ 0) :
    ∃ l ∈ piIntegralAdeles (𝓞 E) E n, ∃ (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]),
      y = D.finFrameVector 1 1 0 w b + l := by
  classical
  set F := (D.adelicFramesAt 1 1).2
  set K : Matrix n p 𝔸ᶠ[E] := F.submatrix id fun j ↦ Sum.inl (Sum.inr j)
  set L : Matrix p n 𝔸ᶠ[E] := Fᴴ.submatrix (fun j ↦ Sum.inl (Sum.inl j)) id
  have hK (c : p → 𝔸ᶠ[E]) : K *ᵥ c = D.finFrameVector 1 1 0 0 c := by
    ext i
    simp [K, F, finFrameVector_def, mulVec, dotProduct, Fintype.sum_sum_type]
  have hFv (a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
      Fᴴ *ᵥ D.finFrameVector 1 1 a w b = Sum.elim (Sum.elim b a) w :=
    D.conjTranspose_mulVec_finFrameVector 1 1 a w b
  have hKa (a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
      Kᴴ *ᵥ D.finFrameVector 1 1 a w b = a := by
    funext i
    exact congrFun (hFv a w b) (Sum.inl (Sum.inr i))
  have hLK : L * K = 1 := by
    refine Matrix.ext_of_mulVec_single fun c ↦ ?_
    rw [← mulVec_mulVec, hK, one_mulVec]
    funext j
    exact congrFun (hFv 0 0 _) (Sum.inl (Sum.inl j))
  obtain ⟨t, -, Y, M, hMY, hKt⟩ := Subring.IsValuationPair.exists_blockTriangular_mul_eq_map
    (isValuationPair_integralAdeles (𝓞 E) E) (fun _ : p ↦ (0 : ℕ)) hLK
  obtain ⟨a, w, b, rfl⟩ := D.exists_eq_finFrameVector 1 1 y
  set v := (t : Matrix p p 𝔸ᶠ[E])ᴴ *ᵥ a with hv_def
  -- `v` is integral: `ψ₀(v_i u) = 1` for every integral `u`.
  have hv : v ∈ piIntegralAdeles (𝓞 E) E p := by
    refine mem_piIntegralAdeles.2 fun i ↦ (W.forall_selfDualAddChar_mul_eq_one_iff _).1
      fun u hu ↦ ?_
    set c : p → 𝔸ᶠ[E] := Pi.single i (star u)
    set z := K *ᵥ ((t : Matrix p p 𝔸ᶠ[E]) *ᵥ c) with hz_def
    have hz : z = D.finFrameVector 1 1 0 0 ((t : Matrix p p 𝔸ᶠ[E]) *ᵥ c) := hK _
    have hz_int : z ∈ piIntegralAdeles (𝓞 E) E n := by
      refine mem_piIntegralAdeles.2 fun k ↦ ?_
      rw [hz_def, mulVec_mulVec, hKt]
      simp only [c, mulVec_single]
      exact mul_mem (Y k i).property (IsCMField.star_mem_integralAdeles_iff.2 hu)
    have h_one := hT.selfDualAddChar_eq_one_of_finZeroTerm_ne_zero h₄ h₇ hy (hz ▸ hz_int)
    rw [← hz] at h_one
    have h_dot : star z ⬝ᵥ D.finFrameVector 1 1 a w b = v i * u := by
      rw [hz, star_finFrameVector_dotProduct, star_mulVec, ← dotProduct_mulVec]
      simp [c, v, mul_comm]
    rwa [h_dot] at h_one
  obtain ⟨l, hl, hKl⟩ := exists_mem_piIntegralAdeles_conjTranspose_mulVec_eq hMY hKt hv
  obtain ⟨a', w', b', hl_eq⟩ := D.exists_eq_finFrameVector 1 1 l
  obtain rfl : a' = a := by rw [← hKl, hl_eq, hKa]
  refine ⟨l, hl, w - w', b - b', ?_⟩
  rw [hl_eq, ← finFrameVector_add, zero_add, sub_add_cancel, sub_add_cancel]

include h₄ h₇ in
/-- **The finite zero term does not vanish at the vacuum.** Let `T` have the mixed law of `D`,
`T_0 ≠ 0`, and let `g` be adapted to `1`. Then `Z_f(vac) ≠ 0`. -/
theorem IsAdapted.finZeroTerm_dataVacuum_ne_zero (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g 1)
    (hT0 : T 0 ≠ 0) : W.finZeroTerm T g (W.dataVacuum s) ≠ 0 := by
  intro h0
  -- Otherwise `Z_f` vanishes on every finite translate of the vacuum.
  have h_translate (y : n → 𝔸ᶠ[E]) :
      W.finZeroTerm T g (W.finHeisenbergOp s y (W.dataVacuum s)) = 0 := by
    by_contra hy
    obtain ⟨l, hl, w, b, rfl⟩ := hT.exists_eq_finFrameVector_add_of_finZeroTerm_ne_zero h₄ h₇ hy
    refine hy ?_
    rw [W.finHeisenbergOp_dataVacuum_eq_smul_add s _ (neg_mem hl), add_neg_cancel_right, map_smul,
      hT.finZeroTerm_finHeisenbergOp_finFrameVector h₄ h₇, h0, map_zero, smul_zero]
  have h_le : W.finitePart s ≤ LinearMap.ker (W.finZeroTerm T g).toLinearMap := by
    rw [finitePart_def, Submodule.span_le, Set.range_subset_iff]
    exact h_translate
  -- But `Z_f(ω(g_f) vac) = T_0(ω(g) vac)` is a nonzero multiple of the vacuum.
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  have hc0 := hT.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hT0 hc
  have hmem := W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇
    (adelicUnitaryGroup.finitePart E s g) (W.dataVacuum_mem_finitePart s)
  have hcancel : W.dataWeilRep s h₄ h₇
      (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)⁻¹)
        (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s
          (adelicUnitaryGroup.finitePart E s g)) (W.dataVacuum s)) = W.dataVacuum s :=
    DFunLike.congr_fun (show W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s
      (adelicUnitaryGroup.finitePart E s g)⁻¹) * W.dataWeilRep s h₄ h₇
        (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s g)) = 1 by
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]) _
  have h_zero := h_le hmem
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W.finZeroTerm_apply_eq h₄ h₇, hcancel,
    projReal_dataVacuum, hc 0] at h_zero
  simp [hc0, W.dataVacuum_ne_zero s₀] at h_zero
  have h_norm : ‖W.adelicVacuum p (0, 0)‖ = 1 := by
    rw [Prod.mk_zero_zero, ← W.finVec_zero, finVec_eq_coordEquiv, adelicVacuum_coordEquiv,
      Fock.gaussian_zero, one_mul, finiteVacuum_of_mem W (zero_mem _), Circle.norm_coe]
  simp [h_zero] at h_norm

section Levi

variable (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The finite zero term under finite points of the parabolic.** Let `Z_f` be the finite zero
term of the slices of `D`. If a finite point `γ ∈ G_f` maps the adelic frame `k` to `k a` for
`a ∈ GL_p(𝔸_f)` and acts on the core modulo `k` by `g₀`, then
`Z_f(ω(γ) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) Z_f(f)`, where `χ_𝔸 = υ |·|^{−1/2}` is the adelic character
of the Weil data. Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta
functional of `V₀` for a finite right-invariant measure on the core quotient and `μ` is a
right-invariant measure on `𝔸^p / E^p`. -/
theorem finZeroTerm_slice_dataWeilRep_ofFinite {γ : finiteAdelicUnitaryGroup E n}
    {a : GL p 𝔸ᶠ[E]} {g₀ : adelicUnitaryGroup E s₀}
    (hk : ∀ v, adelicUnitaryGroup.ofFinite E s γ • D.kVec v =
      D.kVec (Prod.adelicMulVec ((1 : Matrix p p (InfiniteAdeleRing E)),
        (a : Matrix p p 𝔸ᶠ[E])) v))
    (hcore : ∀ w, ∃ b, adelicUnitaryGroup.ofFinite E s γ • D.coreVec w =
      D.coreVec (g₀ • w) + D.kVec b) (f : W.spaceOfData s) :
    W.finZeroTerm (D.slice W μ θ θ₀) g
        (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s γ) f) =
      (W.adelicChar (IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det a)) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ g₀ (W.finZeroTerm (D.slice W μ θ θ₀) g f) := by
  have h := D.zeroTerm_dataWeilRep_of_smul_kVec W μ hθ h₄ h₇ hθ₀ (a := (1, a))
    (by simpa using hk) hcore
  rw [finZeroTerm_apply, finZeroTerm_apply, ← dataWeilRep_ofFinite_realIntegrated, slice_zero, h]
  simp

end Levi

end IsotropicSplitting

end TauCeti
