/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
public import TauCeti.NumberTheory.ThetaLift.StandardData.IntegralFrame

/-!
# The plane row datum in two integral frames

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `S′` over `S` along a
line, with adapted frame `P_A = (K_A | I_A | L_A)` and dual frame `Q_A = (K_A^∨; I_A^∨; L_A^∨)`,
let `σ : b ⊕ m′ ≃ n′` be coordinates of `S′`, `y` an integral `b × n` matrix and `π : 𝔸_f → F` a
map reading a set `A` of finite places. Let `P_X = (K | I | L)` be an integral frame of `O^{m′}`
along a line, with core `m`, and `σ_X : b ⊕ m ≃ n` coordinates of `S`.

This file evaluates the plane row datum of `y` at the matrices
`K α K_A^∨ + (K r + I Y) I_A^∨ + (K c₂ + I v + L c₃) L_A^∨`, the points at which the terms along a
line read it: it is a constant `χ⁻¹(u)`, independent of `y, α, c₂, c₃, r, Y, v`, times
`χ⁻¹(α) χ⁻¹(c₃)`, times the standard row datum of `y` at `Y`, when `r`, `c₂` and `v` are
integral, and `0` otherwise. Here `χ⁻¹` is extended by zero off `O`, so the value also vanishes
unless `α` and `c₃` are units of `O`.

These are the points of the finite frames of the splitting of `Hom(S′, T′)` induced by `D`
(`TauCeti.IsotropicSplitting.homSource`), seen from `1` and read through `π`, at
`(K α, V w, K r + I Y)`, where `V ∈ GL_{m′ × 1}(O)` is `P_X` with its columns read through an
identification `e` of `m′ × 1` with `1 ⊕ (m ⊕ 1)` (`TauCeti.IntegralFrame.toGL`): there the plane
row datum factors over the coordinates of `w`, with the indicator of `O` in each coordinate and
`χ⁻¹` in the coordinate that `e` sends to the last line.

They are also the points of the finite frames of the splitting of `Hom(S′, T′)` induced by a
base-adapted splitting `X` of `T′` over `T`, with adapted frame `P_X`
(`TauCeti.IsotropicSplitting.homTarget`), at `(c L_A^∨, V w, Y I_A^∨ + v L_A^∨)`, where now
`V ∈ GL_{1 × n′}(O)` is the transpose of `Q_A` (`TauCeti.IntegralFrame.transpose`) with its
columns read through `e : 1 × n′ ≃ 1 ⊕ (n ⊕ 1)`: there the plane row datum factors in the same
way, with `χ⁻¹` in the coordinate that `e` sends to the first line.

## Main results

* `TauCeti.IsotropicSplitting.exists_planeRowDatum_apply_integralFrame_eq`: the plane row datum in
  two integral frames.
* `TauCeti.IsotropicSplitting.exists_planeRowDatum_homSource_toGL_eq`: the plane row datum at the
  finite frame vectors of the splitting induced by `D`, as a product over the coordinates of the
  frame variable.
* `TauCeti.IsotropicSplitting.exists_planeRowDatum_homTarget_toGL_eq`: the same at the finite
  frame vectors of the splitting induced by `X`.

## References

A step of the proof of `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where it is stated
(`New.Exchange.stdRowDatum_frameAt_lineTermSplitting`) for the frame of one composite splitting
`New.Exchange.lineTermSplitting`; here it is stated for any integral frame `P_X` along a line.
The factorization over the coordinates of the frame variable is the step `h_factor` of the same
proof, there in the frame of the composite splitting and here in the frame variable `V w` of the
splitting induced by `D`. The source treats both signs `β` of the term along the line at once;
the factorization in the frames of the splitting induced by `X` is the step for the dual term.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n n' b m m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}
  {D : IsotropicSplitting S'.gram S.gram Unit} (hD : IsBaseAdapted S' S D) (h : ReadsAt O A π)
  (σ : b ⊕ m' ≃ n') (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)

open scoped Classical in
/-- **The plane row datum in two integral frames.** Let `D` split `S′` over `S` along a line, with
adapted frame `P_A = (K_A | I_A | L_A)` and dual frame `Q_A = (K_A^∨; I_A^∨; L_A^∨)`, and let
`P_X = (K | I | L)` be an integral frame of `O^{m′}` along a line, with core `m`. For coordinates
`σ_X : b ⊕ m ≃ n` of `S` there is a unit `u` of `O` such that for every integral `b × n` matrix
`y`, the plane row datum of `y` at the matrix
`K α K_A^∨ + (K r + I Y) I_A^∨ + (K c₂ + I v + L c₃) L_A^∨` is `χ⁻¹(u) χ⁻¹(α) χ⁻¹(c₃)` times
the standard row datum of `y` at `Y` (both read in the coordinates `σ_X`) if `r`, `c₂` and `v`
are integral, and `0` otherwise. Here `χ⁻¹` is extended by zero off `O`, so the value also
vanishes unless `α` and `c₃` are units of `O`. -/
theorem exists_planeRowDatum_apply_integralFrame_eq (PX : IntegralFrame O m' m Unit)
    (σX : b ⊕ m ≃ n) :
    ∃ u : Oˣ, ∀ (y : Matrix b n O) (α c₂ c₃ : F) (r : n → F) (Y : Matrix m n F)
      (v : m → F),
      (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ)
          (fun q ↦ (PX.K * of (fun _ _ ↦ α) * (adaptedFrame hD h).dualK +
            (PX.K * of (fun _ j ↦ r j) + PX.I * Y) * (adaptedFrame hD h).dualI +
              (PX.K * of (fun _ _ ↦ c₂) + PX.I * of (fun i _ ↦ v i) + PX.L * of (fun _ _ ↦ c₃)) *
                (adaptedFrame hD h).dualL : Matrix m' n' F) q.1 q.2) =
        (χ u)⁻¹ * ((if (∀ j, r j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
          O.invExtend χ α * O.invExtend χ c₃ *
            O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) := by
  obtain ⟨u, hu⟩ :=
    O.exists_standardRowDatum_integralFrame_triangular_eq χ (adaptedFrame hD h) PX σ σX
  -- The plane row datum is the standard row datum of `y I_A^∨`, read in the coordinates `σ`.
  refine ⟨u, fun y α c₂ c₃ r Y v ↦ ?_⟩
  rw [planeRowDatum_apply, ← hu y α c₂ c₃ r Y v]
  congr 1
  exact Matrix.ext fun i j ↦ Subtype.ext (coe_planeRow_apply hD h σ y i j)

variable {t' : m' → ℤˣ} (T' : FramedHermitianSpace E t') in
open scoped Classical in
/-- **The plane row datum in the frames of the induced splitting.** Let `D` split `S′` over `S`
along a line and `P_X = (K | I | L)` be an integral frame of `O^{m′}` along a line, with core `m`;
let `V ∈ GL_{m′ × 1}(O)` be `P_X` with its columns read through `e : m′ × 1 ≃ 1 ⊕ (m ⊕ 1)`
(`TauCeti.IntegralFrame.toGL`). For coordinates `σ_X : b ⊕ m ≃ n` of `S` there is a unit `u` of
`O` such that for every integral `b × n` matrix `y`, the plane row datum of `y` at the finite
frame vector `F(K α, V w, K r + I Y)` of the splitting of `Hom(S′, T′)` induced by `D`, seen from
`1` and read through `π`, is
`Π_i 1_O(w_i) f_i(w_i)` times `χ⁻¹(u) χ⁻¹(α)` times the standard row datum of `y` at `Y` (both
read in the coordinates `σ_X`) if `r` is integral, and `0` otherwise. Here `f_i = χ⁻¹` for the
coordinate `i` that `e` sends to the last line, `f_i = 1` for the others, and `χ⁻¹` is extended
by zero off `O`. -/
theorem exists_planeRowDatum_homSource_toGL_eq (PX : IntegralFrame O m' m Unit) (σX : b ⊕ m ≃ n)
    (e : m' × Unit ≃ Unit ⊕ (m ⊕ Unit)) :
    ∃ u : Oˣ, ∀ (y : Matrix b n O) (α : F) (r : n → F) (Y : Matrix m n F) (w : m' × Unit → F),
      (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ)
          (((D.homSource T').adelicFramesAt 1 (T'.homScaling Unit)).2.map π *ᵥ
            Sum.elim (Sum.elim (fun q ↦ PX.K q.1 () * α)
              (((PX.toGL (Equiv.prodPUnit m') e : Matrix (m' × Unit) (m' × Unit) O).map
                O.subtype) *ᵥ w))
              (fun q ↦ (PX.K * of (fun _ j ↦ r j) + PX.I * Y : Matrix m' n F) q.1 q.2)) =
        (∏ i, if w i ∈ O then (if e i = .inr (.inr ()) then O.invExtend χ (w i) else 1) else 0) *
          ((χ u)⁻¹ * ((if ∀ j, r j ∈ O then 1 else 0) * O.invExtend χ α *
            O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j)))) := by
  obtain ⟨u, hu⟩ := exists_planeRowDatum_apply_integralFrame_eq hD h σ χ hχ PX σX
  refine ⟨u, fun y α r Y w ↦ ?_⟩
  -- The coordinates of the frame variable `V w` in the frame `P_X`.
  set c₂ := w (e.symm (.inl ()))
  set v : m → F := fun i ↦ w (e.symm (.inr (.inl i)))
  set c₃ := w (e.symm (.inr (.inr ())))
  have h_line : (of fun i (_ : Unit) ↦ PX.K i () * α : Matrix m' Unit F) =
      PX.K * of (fun _ _ ↦ α) := by
    ext i k
    simp [Matrix.mul_apply]
  have h_frame : (of fun i (k : Unit) ↦
      (((PX.toGL (Equiv.prodPUnit m') e : Matrix (m' × Unit) (m' × Unit) O).map O.subtype) *ᵥ w)
        (i, k) : Matrix m' Unit F) =
      PX.K * of (fun _ _ ↦ c₂) + PX.I * of (fun i _ ↦ v i) + PX.L * of (fun _ _ ↦ c₃) := by
    ext i k
    rw [of_apply, IntegralFrame.toGL_map_mulVec]
    simp [Matrix.mul_apply, mulVec, dotProduct, c₂, v, c₃, add_assoc]
  have h_pt : ((D.homSource T').adelicFramesAt 1 (T'.homScaling Unit)).2.map π *ᵥ
      Sum.elim (Sum.elim (fun q ↦ PX.K q.1 () * α)
        (((PX.toGL (Equiv.prodPUnit m') e : Matrix (m' × Unit) (m' × Unit) O).map O.subtype) *ᵥ w))
        (fun q ↦ (PX.K * of (fun _ j ↦ r j) + PX.I * Y : Matrix m' n F) q.1 q.2) =
      fun q ↦ (PX.K * of (fun _ _ ↦ α) * (adaptedFrame hD h).dualK +
        (PX.K * of (fun _ j ↦ r j) + PX.I * Y) * (adaptedFrame hD h).dualI +
          (PX.K * of (fun _ _ ↦ c₂) + PX.I * of (fun i _ ↦ v i) + PX.L * of (fun _ _ ↦ c₃)) *
            (adaptedFrame hD h).dualL : Matrix m' n' F) q.1 q.2 := by
    rw [adelicFramesAt_homSource_one_homScaling_snd_map_mulVec, adaptedFrame_dualK,
      adaptedFrame_dualI, adaptedFrame_dualL, ← h_line, ← h_frame]
    -- The two sides differ only in the `of` wrappers of the first two coordinates.
    rfl
  -- The indicators of `O` in the coordinates of `w`, and `χ⁻¹` in the last one.
  have h_prod : (∏ i, if w i ∈ O then (if e i = .inr (.inr ()) then O.invExtend χ (w i) else 1)
      else 0) =
        (if c₂ ∈ O then 1 else 0) * ((if ∀ i, v i ∈ O then 1 else 0) * O.invExtend χ c₃) := by
    rw [← e.symm.prod_comp]
    by_cases hc₃ : c₃ ∈ O <;>
      simp [Fintype.prod_sum_type, Finset.prod_boole, Unique.forall_iff, c₂, v, c₃, hc₃]
  rw [h_pt, hu, h_prod]
  by_cases hr : ∀ j, r j ∈ O <;> by_cases hc₂ : c₂ ∈ O <;> by_cases hv : ∀ i, v i ∈ O <;>
    simp [hr, hc₂, hv, mul_assoc, mul_left_comm, mul_comm]

variable {t : m → ℤˣ} {t' : m' → ℤˣ} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} {X : IsotropicSplitting T'.gram T.gram Unit}
  (hX : IsBaseAdapted T' T X) in
include hX in
open scoped Classical in
/-- **The plane row datum in the frames of the splitting of maps into `T′`.** Let `D` split `S′`
over `S` and `X` split `T′` over `T` along lines, both base-adapted, with adapted frames `P_A` and
`P_X = (K | I | L)`; let `V ∈ GL_{1 × n′}(O)` be the transpose of the dual frame
`Q_A = (K_A^∨; I_A^∨; L_A^∨)` of `D`, with its columns read through `e : 1 × n′ ≃ 1 ⊕ (n ⊕ 1)`
(`TauCeti.IntegralFrame.transpose`, `TauCeti.IntegralFrame.toGL`). For coordinates `σ_X : b ⊕ m ≃ n`
of `S` there is a unit `u` of `O` such that for every integral `b × n` matrix `y`, the plane row
datum of `y` at the finite frame vector `F(c L_A^∨, V w, Y I_A^∨ + v L_A^∨)` of the splitting of
`Hom(S′, T′)` induced by `X`, seen from `1` and read through `π`, is `Π_i 1_O(w_i) f_i(w_i)` times
`χ⁻¹(u) χ⁻¹(c)` times the standard row datum of `y` at `Y` (both read in the coordinates `σ_X`) if
`v` is integral, and `0` otherwise. Here `f_i = χ⁻¹` for the coordinate `i` that `e` sends to the
first line, `f_i = 1` for the others, and `χ⁻¹` is extended by zero off `O`. -/
theorem exists_planeRowDatum_homTarget_toGL_eq (σX : b ⊕ m ≃ n)
    (e : Unit × n' ≃ Unit ⊕ (n ⊕ Unit)) :
    ∃ u : Oˣ, ∀ (y : Matrix b n O) (c : F) (Y : Matrix m n F) (v : m → F)
      (w : Unit × n' → F),
      (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ)
          (((X.homTarget S').adelicFramesAt 1 (S'.homTargetScaling Unit)).2.map π *ᵥ
            Sum.elim (Sum.elim (fun q ↦ c * (adaptedFrame hD h).dualL () q.2)
              ((((adaptedFrame hD h).transpose.toGL (Equiv.punitProd n') e :
                Matrix (Unit × n') (Unit × n') O).map O.subtype) *ᵥ w))
              (fun q ↦ (Y * (adaptedFrame hD h).dualI +
                of (fun i _ ↦ v i) * (adaptedFrame hD h).dualL : Matrix m n' F) q.1 q.2)) =
        (∏ i, if w i ∈ O then (if e i = .inl () then O.invExtend χ (w i) else 1) else 0) *
          ((χ u)⁻¹ * ((if ∀ i, v i ∈ O then 1 else 0) * O.invExtend χ c *
            O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j)))) := by
  set PA := adaptedFrame hD h
  set PX := adaptedFrame hX h
  obtain ⟨u, hu⟩ := exists_planeRowDatum_apply_integralFrame_eq hD h σ χ hχ PX σX
  refine ⟨u, fun y c Y v w ↦ ?_⟩
  -- The coordinates of the frame variable `V w` in the dual frame `Q_A`.
  set α := w (e.symm (.inl ()))
  set r : n → F := fun j ↦ w (e.symm (.inr (.inl j)))
  set c₂ := w (e.symm (.inr (.inr ())))
  have h_line : (of fun (_ : Unit) j ↦ c * PA.dualL () j : Matrix Unit n' F) =
      of (fun _ _ ↦ c) * PA.dualL := by
    ext k j
    simp [Matrix.mul_apply]
  have h_frame : (of fun k j ↦
      ((((PA.transpose.toGL (Equiv.punitProd n') e : Matrix (Unit × n') (Unit × n') O).map
        O.subtype) *ᵥ w) (k, j)) : Matrix Unit n' F) =
      of (fun _ _ ↦ α) * PA.dualK + of (fun _ j ↦ r j) * PA.dualI +
        of (fun _ _ ↦ c₂) * PA.dualL := by
    ext k j
    rw [of_apply, IntegralFrame.toGL_map_mulVec]
    simp [Matrix.mul_apply, mulVec, dotProduct, α, r, c₂, add_assoc, mul_comm]
  have h_pt : ((X.homTarget S').adelicFramesAt 1 (S'.homTargetScaling Unit)).2.map π *ᵥ
      Sum.elim (Sum.elim (fun q ↦ c * PA.dualL () q.2)
        (((PA.transpose.toGL (Equiv.punitProd n') e :
          Matrix (Unit × n') (Unit × n') O).map O.subtype) *ᵥ w))
        (fun q ↦ (Y * PA.dualI + of (fun i _ ↦ v i) * PA.dualL : Matrix m n' F) q.1 q.2) =
      fun q ↦ (PX.K * of (fun _ _ ↦ α) * PA.dualK +
        (PX.K * of (fun _ j ↦ r j) + PX.I * Y) * PA.dualI +
          (PX.K * of (fun _ _ ↦ c₂) + PX.I * of (fun i _ ↦ v i) + PX.L * of (fun _ _ ↦ c)) *
            PA.dualL : Matrix m' n' F) q.1 q.2 := by
    rw [adelicFramesAt_homTarget_one_homTargetScaling_snd_map_mulVec]
    refine funext fun q ↦ congrFun (congrFun ?_ q.1) q.2
    -- `of` is the identity on matrices.
    have h_eta : (of fun d j ↦ (Y * PA.dualI + of (fun i _ ↦ v i) * PA.dualL : Matrix m n' F) d j) =
        Y * PA.dualI + of (fun i _ ↦ v i) * PA.dualL := rfl
    dsimp only
    rw [h_line, h_frame, h_eta]
    simp only [PX, adaptedFrame_K, adaptedFrame_I, adaptedFrame_L, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
    abel
  -- The indicators of `O` in the coordinates of `w`, and `χ⁻¹` in the first one.
  have h_prod : (∏ i, if w i ∈ O then (if e i = .inl () then O.invExtend χ (w i) else 1)
      else 0) =
        O.invExtend χ α * ((if ∀ j, r j ∈ O then 1 else 0) * if c₂ ∈ O then 1 else 0) := by
    rw [← e.symm.prod_comp]
    by_cases hα : α ∈ O <;> by_cases hr : ∀ j, r j ∈ O <;> by_cases hc₂ : c₂ ∈ O <;>
      simp_all [Fintype.prod_sum_type, Finset.prod_boole, α, r, c₂]
  rw [h_pt, hu, h_prod]
  by_cases hr : ∀ j, r j ∈ O <;> by_cases hc₂ : c₂ ∈ O <;> by_cases hv : ∀ i, v i ∈ O <;>
    simp [hr, hc₂, hv, mul_assoc, mul_left_comm, mul_comm]

end IsotropicSplitting

end TauCeti
