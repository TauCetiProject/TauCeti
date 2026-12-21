/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Finrank
public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNFiltration
public import TauCeti.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Representation
import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction
import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
import TauCeti.Examples.CategoryTheory.Abelian.WeakStabilityFunction
import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.DimensionVector

/-!
# Checks: stability functions

* On finite-dimensional vector spaces, `Z(V) = dim V · w` is a stability function when
  `0 < arg w` (`finrankMul`), and every nonzero space is then semistable of phase `arg w / π`
  (`isSemistable_finrankMul`, `phase_finrankMul`). So `Z = i·dim` makes every nonzero space
  semistable of phase `1/2` (`isSemistable_iFinrank`), and `Z = -dim` makes every nonzero space
  semistable of phase `1` (`isSemistable_negFinrank`).
* `Z = dim` is not a stability function (`not_exists_centralCharge_eq_finrank`), on finitely
  generated modules over any Noetherian ring, in any universe in which the ring is small: a
  stability function is a weak one
  (`CategoryTheory.StabilityFunction.toWeakStabilityFunction`), and no weak stability function has
  charge `dim` (`TauCeti.Examples.WeakStabilityFunction.not_exists_centralCharge_eq_finrank`).
* On finite-dimensional representations of the quiver `1 → 2`
  (`TauCeti.Quiver.Kronecker.A2Rep`), the charges `Z(M) = d₁ z₁ + d₂ z₂` of a representation with
  dimension vector `(d₁, d₂)` form a stability function `a2Charge` whenever `0 < arg z₁` and
  `0 < arg z₂`. Write `S₁`, `S₂` for the simple representations at the source and the target and
  `P₁` for the projective at the source, with dimension vector `(1, 1)`.
* For `Z(S₁) = -1 + i` and `Z(S₂) = 1 + i` (`stableCharge`), the phases are
  `φ(S₂) = 1/4 < φ(P₁) = 1/2 < φ(S₁) = 3/4` (`phase_stableCharge`), and `P₁` is semistable
  (`isSemistable_stableCharge_projSrc`): a subrepresentation of `P₁` has `d₁ ≤ d₂`
  (`TauCeti.Quiver.Kronecker.dimVector_src_le_tgt_of_mono`).
* With the values exchanged (`exchangedCharge`), `S₂ ⊂ P₁` has phase `3/4 > 1/2 = φ(P₁)`, so `P₁`
  is not semistable (`not_isSemistable_exchangedCharge_projSrc`). Its Harder–Narasimhan filtration
  is `0 ⊂ S₂ ⊂ P₁` (`hnFiltrationProjSrc`, with steps `hnFiltrationProjSrc_chain_one` and
  `hnFiltrationProjSrc_chain_add_two`): every Harder–Narasimhan filtration of `P₁` has two
  factors, its first step is the image of the inclusion `S₂ → P₁`
  (`TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`), and its factors are isomorphic to `S₂` and `S₁`
  (`hnFiltration_projSrc`).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.Quiver.Kronecker

namespace TauCeti.Examples.StabilityFunction

universe u v

/-! ### Vector spaces -/

section VectorSpace

section Ring

variable (R : Type u) [Ring R] [IsNoetherianRing R] [Small.{v} R]

/-- **`Z = dim` is not a stability function** on finitely generated modules over a Noetherian
ring `R`, in any universe `v` in which `R` is small, in particular on finite-dimensional vector
spaces, as it is not a weak stability function
(`TauCeti.Examples.WeakStabilityFunction.not_exists_centralCharge_eq_finrank`). -/
theorem not_exists_centralCharge_eq_finrank :
    ¬ ∃ Z : StabilityFunction.{u} (FGModuleCat.{v} R),
      ∀ V : FGModuleCat.{v} R, Z.centralCharge (AbelianK0.of V) = Module.finrank R V :=
  fun ⟨Z, hZ⟩ ↦ Examples.WeakStabilityFunction.not_exists_centralCharge_eq_finrank R
    ⟨Z.toWeakStabilityFunction, fun V ↦ by
      rw [StabilityFunction.toWeakStabilityFunction_centralCharge, hZ]⟩

end Ring

variable (k : Type u) [DivisionRing k]

/-- The stability function `V ↦ dim V · w` on finite-dimensional vector spaces, for `0 < arg w`:
dimension on `K₀` (`TauCeti.AbelianK0.finrank`) followed by `n ↦ n • w`. -/
def finrankMul (w : ℂ) (hw : 0 < w.arg) :
    StabilityFunction.{u} (FGModuleCat.{v} k) where
  centralCharge := (zmultiplesHom ℂ w).comp (AbelianK0.finrank k)
  arg_pos V h := by
    have : Nontrivial V := not_subsingleton_iff_nontrivial.1
      (fun hs ↦ h (FGModuleCat.isZero_iff_subsingleton.2 hs))
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AbelianK0.finrank_of,
      zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    rwa [Complex.arg_natCast_mul Module.finrank_pos.ne']

variable {k} {w : ℂ} {hw : 0 < w.arg}

/-- The charge of `V` is `dim V · w`. -/
@[simp]
theorem _root_.FGModuleCat.finrankMul_centralCharge_of (V : FGModuleCat.{v} k) :
    (finrankMul k w hw).centralCharge (AbelianK0.of V) = Module.finrank k V * w := by
  simp [finrankMul]

/-- Every nonzero space has phase `arg w / π`. -/
theorem phase_finrankMul {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (finrankMul k w hw).phase V = w.arg / Real.pi := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1
    (fun hs ↦ hV (FGModuleCat.isZero_iff_subsingleton.2 hs))
  rw [StabilityFunction.phase_apply, FGModuleCat.finrankMul_centralCharge_of,
    Complex.arg_natCast_mul Module.finrank_pos.ne']

/-- Every nonzero space is semistable. -/
theorem isSemistable_finrankMul {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (finrankMul k w hw).IsSemistable V :=
  ⟨hV, fun _ _ _ hY ↦ (phase_finrankMul hY).trans_le (phase_finrankMul hV).ge⟩

variable (k) in
/-- **`Z = i·dim` is a stability function** on finite-dimensional vector spaces. -/
def iFinrank : StabilityFunction.{u} (FGModuleCat.{v} k) :=
  finrankMul k Complex.I (by simp [Real.pi_pos])

/-- `Z = i·dim` is `finrankMul` at `w = i`. -/
theorem iFinrank_def : iFinrank k = finrankMul k Complex.I (by simp [Real.pi_pos]) := (rfl)

/-- **`Z = i·dim`: every nonzero space is semistable of phase `1/2`.** -/
theorem isSemistable_iFinrank {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (iFinrank k).IsSemistable V ∧ (iFinrank k).phase V = 1 / 2 := by
  rw [iFinrank_def, phase_finrankMul hV, Complex.arg_I]
  exact ⟨isSemistable_finrankMul hV, by field_simp⟩

variable (k) in
/-- **`Z = -dim` is a stability function** on finite-dimensional vector spaces. -/
def negFinrank : StabilityFunction.{u} (FGModuleCat.{v} k) :=
  finrankMul k (-1) (by simp [Real.pi_pos])

/-- `Z = -dim` is `finrankMul` at `w = -1`. -/
theorem negFinrank_def : negFinrank k = finrankMul k (-1) (by simp [Real.pi_pos]) := (rfl)

/-- **`Z = -dim`: every nonzero space is semistable of phase `1`.** -/
theorem isSemistable_negFinrank {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (negFinrank k).IsSemistable V ∧ (negFinrank k).phase V = 1 := by
  rw [negFinrank_def, phase_finrankMul hV, Complex.arg_neg_one, div_self Real.pi_ne_zero]
  exact ⟨isSemistable_finrankMul hV, rfl⟩

end VectorSpace

/-! ### The quiver `1 → 2` -/

section A2

variable {k : Type u} [Field k]

variable (k) in
/-- The stability function `Z(M) = d₁ z₁ + d₂ z₂` on representations of dimension vector
`(d₁, d₂)`, for `z₁` and `z₂` of positive argument: the dimension vector on `K₀`
(`TauCeti.quiverRepDimensionVectorK0`) followed by `d ↦ d₁ • z₁ + d₂ • z₂`. -/
def a2Charge (z₁ z₂ : ℂ) (h₁ : 0 < z₁.arg) (h₂ : 0 < z₂.arg) :
    StabilityFunction.{u} (A2Rep k) where
  centralCharge :=
    AddMonoidHom.comp
      ((zmultiplesHom ℂ z₁).comp (Pi.evalAddMonoidHom (fun _ : Quiver.Kronecker Unit ↦ ℤ) src) +
        (zmultiplesHom ℂ z₂).comp (Pi.evalAddMonoidHom (fun _ : Quiver.Kronecker Unit ↦ ℤ) tgt))
      ((quiverRepDimensionVectorK0 k _).comp ((ExactK0.ofLE fun S hS ↦
        (IsFinDim.exactStructure_conflation_iff k _ S).2
          ((ShortExact.shortExact_map_iff _).2 ((ExactStructure.abelian_conflation S).1 hS))).comp
        (AbelianK0.toExactK0 _).toAddMonoidHom))
  arg_pos M hM := by
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AbelianK0.toExactK0_of,
      ExactK0.ofLE_of, quiverRepDimensionVectorK0_of, add_apply,
      Pi.evalAddMonoidHom_apply, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    have hd : dimVector M.obj ≠ 0 := mt IsFinDim.isZero_iff_dimVector_eq_zero.2 hM
    have ha := not_and_or.mp (mt Quiver.Kronecker.eq_zero_iff.mpr hd)
    have hpos {d : ℕ} {z : ℂ} (hd : d ≠ 0) (hz : 0 < z.arg) : 0 < ((d : ℂ) * z).arg := by
      rwa [Complex.arg_natCast_mul hd]
    rcases eq_or_ne (dimVector M.obj src) 0 with h₁0 | h₁0
    · rw [h₁0, Nat.cast_zero, zero_mul, zero_add]
      exact hpos (ha.resolve_left (not_not.2 h₁0)) h₂
    rcases eq_or_ne (dimVector M.obj tgt) 0 with h₂0 | h₂0
    · rw [h₂0, Nat.cast_zero, zero_mul, add_zero]
      exact hpos h₁0 h₁
    exact Complex.arg_add_pos (hpos h₁0 h₁) (hpos h₂0 h₂)

variable {z₁ z₂ : ℂ} {h₁ : 0 < z₁.arg} {h₂ : 0 < z₂.arg}

/-- The charge of a representation of dimension vector `(d₁, d₂)` is `d₁ z₁ + d₂ z₂`. -/
@[simp]
theorem a2Charge_centralCharge_of (M : A2Rep k) :
    (a2Charge k z₁ z₂ h₁ h₂).centralCharge (AbelianK0.of M) =
      dimVector M.obj src * z₁ + dimVector M.obj tgt * z₂ := by
  simp [a2Charge]

/-- The charge of `S₁` is `z₁`. -/
@[simp high]
theorem a2Charge_centralCharge_simpleSrc :
    (a2Charge k z₁ z₂ h₁ h₂).centralCharge (AbelianK0.of (simpleSrc k)) = z₁ := by
  rw [a2Charge_centralCharge_of, simpleSrc_obj, dimVector_simpleRep]
  simp

/-- The charge of `S₂` is `z₂`. -/
@[simp high]
theorem a2Charge_centralCharge_simpleTgt :
    (a2Charge k z₁ z₂ h₁ h₂).centralCharge (AbelianK0.of (simpleTgt k)) = z₂ := by
  rw [a2Charge_centralCharge_of, simpleTgt_obj, dimVector_simpleRep]
  simp

/-- The charge of `P₁` is `z₁ + z₂`. -/
@[simp high]
theorem a2Charge_centralCharge_projSrc :
    (a2Charge k z₁ z₂ h₁ h₂).centralCharge (AbelianK0.of (projSrc k)) = z₁ + z₂ := by
  rw [a2Charge_centralCharge_of, dimVector_projSrc, dimVector_projSrc]
  simp

variable (k) in
/-- The stability function with `Z(S₁) = -1 + i` and `Z(S₂) = 1 + i`. -/
def stableCharge : StabilityFunction.{u} (A2Rep k) :=
  a2Charge k (-1 + Complex.I) (1 + Complex.I) (Complex.arg_pos_of_im_pos (by simp))
    (Complex.arg_pos_of_im_pos (by simp))

/-- `stableCharge` is `a2Charge` at `z₁ = -1 + i`, `z₂ = 1 + i`. -/
theorem stableCharge_def :
    stableCharge k = a2Charge k (-1 + Complex.I) (1 + Complex.I)
      (Complex.arg_pos_of_im_pos (by simp)) (Complex.arg_pos_of_im_pos (by simp)) := (rfl)

variable (k) in
/-- The stability function with `Z(S₁) = 1 + i` and `Z(S₂) = -1 + i`. -/
def exchangedCharge : StabilityFunction.{u} (A2Rep k) :=
  a2Charge k (1 + Complex.I) (-1 + Complex.I) (Complex.arg_pos_of_im_pos (by simp))
    (Complex.arg_pos_of_im_pos (by simp))

/-- `exchangedCharge` is `a2Charge` at `z₁ = 1 + i`, `z₂ = -1 + i`. -/
theorem exchangedCharge_def :
    exchangedCharge k = a2Charge k (1 + Complex.I) (-1 + Complex.I)
      (Complex.arg_pos_of_im_pos (by simp)) (Complex.arg_pos_of_im_pos (by simp)) := (rfl)

/-- **`Z(S₁) = -1 + i`, `Z(S₂) = 1 + i`: `φ(S₂) = 1/4`, `φ(P₁) = 1/2`, `φ(S₁) = 3/4`.** -/
theorem phase_stableCharge :
    (stableCharge k).phase (simpleTgt k) = 1 / 4 ∧
      (stableCharge k).phase (projSrc k) = 1 / 2 ∧
      (stableCharge k).phase (simpleSrc k) = 3 / 4 := by
  simp only [stableCharge_def, StabilityFunction.phase_apply, a2Charge_centralCharge_simpleTgt,
    a2Charge_centralCharge_projSrc, a2Charge_centralCharge_simpleSrc]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos (by simp)] <;>
    norm_num [Real.arctan_one] <;> field_simp <;> ring

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: `φ(S₁) = 1/4`, `φ(P₁) = 1/2`, `φ(S₂) = 3/4`.** -/
theorem phase_exchangedCharge :
    (exchangedCharge k).phase (simpleSrc k) = 1 / 4 ∧
      (exchangedCharge k).phase (projSrc k) = 1 / 2 ∧
      (exchangedCharge k).phase (simpleTgt k) = 3 / 4 := by
  obtain ⟨h₂, hP, h₁⟩ := phase_stableCharge (k := k)
  simp only [stableCharge_def, exchangedCharge_def, StabilityFunction.phase_apply,
    a2Charge_centralCharge_simpleSrc, a2Charge_centralCharge_simpleTgt,
    a2Charge_centralCharge_projSrc] at h₂ hP h₁ ⊢
  exact ⟨h₂, by rwa [add_comm], h₁⟩

/-- **`Z(S₁) = -1 + i`, `Z(S₂) = 1 + i`: `P₁` is semistable.** -/
theorem isSemistable_stableCharge_projSrc : (stableCharge k).IsSemistable (projSrc k) := by
  refine ⟨not_isZero_projSrc, fun Y i _ hY ↦ ?_⟩
  have h : (dimVector Y.obj src : ℝ) ≤ dimVector Y.obj tgt :=
    Nat.cast_le.2 (dimVector_src_le_tgt_of_mono i)
  rw [StabilityFunction.phase_le_iff_determinant _ hY not_isZero_projSrc]
  simp only [stableCharge_def, a2Charge_centralCharge_of, dimVector_projSrc, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Nat.cast_one]
  linarith [h]

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: `P₁` is not semistable**, since `S₂ ⊂ P₁` has phase
`3/4 > 1/2`. -/
theorem not_isSemistable_exchangedCharge_projSrc :
    ¬ (exchangedCharge k).IsSemistable (projSrc k) := fun h ↦ by
  have := h.phase_le_of_mono (simpleTgtToProjSrc k) (Simple.not_isZero (simpleTgt k))
  rw [phase_exchangedCharge.2.1, phase_exchangedCharge.2.2] at this
  norm_num at this

variable (k) in
/-- The steps `0 ⊂ S₂ ⊂ P₁ = P₁ = ⋯` of the filtration of `P₁`. -/
private def chainProjSrc (i : ℕ) : Subobject (projSrc k) :=
  if i = 0 then ⊥ else if i = 1 then Subobject.mk (simpleTgtToProjSrc k) else ⊤

private theorem monotone_chainProjSrc : Monotone (chainProjSrc k) := fun i j hij ↦ by
  unfold chainProjSrc
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

/-- The first factor `S₂ / 0` of `0 ⊂ S₂ ⊂ P₁` is `S₂`. -/
private def factorZeroIso :
    cokernel (Subobject.ofLE (chainProjSrc k 0) (chainProjSrc k 1)
      (monotone_chainProjSrc zero_le_one)) ≅ simpleTgt k :=
  Subobject.cokernelOfLEIsoOfEq (by simp [chainProjSrc]) (by simp [chainProjSrc]) _ bot_le ≪≫
    cokernelIsoOfEq (zero_of_source_iso_zero _ Subobject.botCoeIsoZero) ≪≫ cokernelZeroIsoTarget ≪≫
    Subobject.underlyingIso (simpleTgtToProjSrc k)

/-- The second factor `P₁ / S₂` of `0 ⊂ S₂ ⊂ P₁` is `S₁`. -/
private def factorOneIso :
    cokernel (Subobject.ofLE (chainProjSrc k 1) (chainProjSrc k 2)
      (monotone_chainProjSrc one_le_two)) ≅ simpleSrc k :=
  Subobject.cokernelOfLEIsoOfEq (by simp [chainProjSrc]) (by simp [chainProjSrc]) _ le_top ≪≫
    cokernel.mapIso _ (simpleTgtToProjSrc k) (Subobject.underlyingIso (simpleTgtToProjSrc k))
      (asIso (⊤ : Subobject _).arrow)
      -- the square; `(asIso (⊤ : Subobject _).arrow).hom` is `(⊤ : Subobject _).arrow` by `rfl`
      ((Subobject.ofLE_arrow _).trans
        (Subobject.underlyingIso_hom_comp_eq_mk (simpleTgtToProjSrc k)).symm) ≪≫
    -- `(a2Sequence k).f` and `(a2Sequence k).X₃` are `simpleTgtToProjSrc k` and `simpleSrc k`
    -- (`a2Sequence_f`, `a2Sequence_X₃`, both `rfl`)
    (cokernelIsCokernel _).coconePointUniqueUpToIso shortExact_a2Sequence.gIsCokernel

variable (k) in
/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: the Harder–Narasimhan filtration `0 ⊂ S₂ ⊂ P₁`.** -/
def hnFiltrationProjSrc : (exchangedCharge k).HNFiltration (projSrc k) where
  n := 2
  chain := chainProjSrc k
  chain_zero := ite_eq_left rfl
  monotone_chain := monotone_chainProjSrc
  chain_eq_top i hi := by simp [chainProjSrc, show i ≠ 0 by omega, show i ≠ 1 by omega]
  isSemistable_factor i hi := by
    interval_cases i
    · exact ((exchangedCharge k).isSemistable_iff_of_iso factorZeroIso).2
        ((exchangedCharge k).isSemistable_of_simple _)
    · exact ((exchangedCharge k).isSemistable_iff_of_iso factorOneIso).2
        ((exchangedCharge k).isSemistable_of_simple _)
  phase_factor_lt i j hij hj := by
    obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    rw [(exchangedCharge k).phase_eq_of_iso factorOneIso,
      (exchangedCharge k).phase_eq_of_iso factorZeroIso, phase_exchangedCharge.1,
      phase_exchangedCharge.2.2]
    norm_num

/-- The filtration `0 ⊂ S₂ ⊂ P₁` has two factors. -/
@[simp]
theorem hnFiltrationProjSrc_n : (hnFiltrationProjSrc k).n = 2 := (rfl)

/-- The first step of the filtration `0 ⊂ S₂ ⊂ P₁` is the image of the inclusion `S₂ → P₁`. -/
@[simp]
theorem hnFiltrationProjSrc_chain_one :
    (hnFiltrationProjSrc k).chain 1 = Subobject.mk (simpleTgtToProjSrc k) := (rfl)

/-- The filtration `0 ⊂ S₂ ⊂ P₁` is `P₁` from step `2` on. -/
@[simp]
theorem hnFiltrationProjSrc_chain_add_two (i : ℕ) : (hnFiltrationProjSrc k).chain (i + 2) = ⊤ :=
  (hnFiltrationProjSrc k).chain_eq_top _ (by simp)

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: every Harder–Narasimhan filtration of `P₁` is
`0 ⊂ S₂ ⊂ P₁`**: it has two factors, its first step is the image of the inclusion `S₂ → P₁`, and
its factors are isomorphic to `S₂` and `S₁`. -/
theorem hnFiltration_projSrc (F : (exchangedCharge k).HNFiltration (projSrc k)) :
    F.n = 2 ∧ F.chain 1 = Subobject.mk (simpleTgtToProjSrc k) ∧
      Nonempty (F.factor 0 ≅ simpleTgt k) ∧ Nonempty (F.factor 1 ≅ simpleSrc k) := by
  obtain rfl := Subsingleton.elim F (hnFiltrationProjSrc k)
  exact ⟨hnFiltrationProjSrc_n, hnFiltrationProjSrc_chain_one, ⟨factorZeroIso⟩, ⟨factorOneIso⟩⟩

end A2

end TauCeti.Examples.StabilityFunction
