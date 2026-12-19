/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Finrank
public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNFiltration
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.DimensionVector
public import TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Checks: stability functions

* On finite-dimensional vector spaces, `Z(V) = dim V · w` is a stability function when
  `0 < arg w` (`finrankMul`), and every nonzero space is then semistable of phase `arg w / π`
  (`isSemistable_finrankMul`, `phase_finrankMul`). So `Z = i·dim` makes every nonzero space
  semistable of phase `1/2` (`isSemistable_iFinrank`), and `Z = -dim` makes every nonzero space
  semistable of phase `1` (`isSemistable_negFinrank`).
* `Z = dim` is not a stability function (`not_exists_centralCharge_eq_finrank`), on finitely
  generated modules over any nontrivial Noetherian ring: the charge `1` of the ring has
  argument `0`.
* On finite-dimensional representations of the quiver `1 → 2` (`A2Rep`), the charges
  `Z(M) = d₁ z₁ + d₂ z₂` of a representation with dimension vector `(d₁, d₂)` form a stability
  function `a2Charge` whenever `0 < Im z₁` and `0 < Im z₂`. Write `S₁`, `S₂` for the simple
  representations at the source and the target and `P₁` for the projective at the source, with
  dimension vector `(1, 1)`.
* For `Z(S₁) = -1 + i` and `Z(S₂) = 1 + i` (`stableCharge`), the phases are
  `φ(S₂) = 1/4 < φ(P₁) = 1/2 < φ(S₁) = 3/4` (`phase_stableCharge`), and `P₁` is semistable
  (`isSemistable_stableCharge_projSrc`): a subrepresentation of `P₁` has `d₁ ≤ d₂`
  (`dimVector_src_le_tgt_of_mono`).
* With the values exchanged (`exchangedCharge`), `S₂ ⊂ P₁` has phase `3/4 > 1/2 = φ(P₁)`, so `P₁`
  is not semistable (`not_isSemistable_exchangedCharge_projSrc`). Its Harder–Narasimhan filtration
  is `0 ⊂ S₂ ⊂ P₁` (`hnFiltrationProjSrc`): every Harder–Narasimhan filtration of `P₁` has two
  factors, its first step is a copy of `S₂` in `P₁`, and its factors are isomorphic to `S₂` and
  `S₁` (`hnFiltration_projSrc`).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.Quiver.Kronecker

namespace TauCeti.Examples.StabilityFunction

universe u v

/-! ### Vector spaces -/

section VectorSpace

section Ring

variable (R : Type u) [Ring R] [IsNoetherianRing R] [Nontrivial R]

/-- **`Z = dim` is not a stability function** on finitely generated modules over a nontrivial
Noetherian ring, in particular on finite-dimensional vector spaces: the charge `1` of `R` has
argument `0`. -/
theorem not_exists_centralCharge_eq_finrank :
    ¬ ∃ Z : StabilityFunction.{u} (FGModuleCat.{u} R),
      ∀ V : FGModuleCat.{u} R, Z.centralCharge (AbelianK0.of V) = Module.finrank R V := by
  rintro ⟨Z, hZ⟩
  have h := Z.arg_pos (FGModuleCat.of R R) fun h ↦
    not_subsingleton R (FGModuleCat.isZero_iff_subsingleton.1 h)
  rw [hZ, Module.finrank_self, Nat.cast_one, Complex.arg_one] at h
  exact lt_irrefl _ h

end Ring

variable (k : Type u) [DivisionRing k]

/-- The stability function `V ↦ dim V · w` on finite-dimensional vector spaces, for `0 < arg w`:
the lift of finrank (`TauCeti.AbelianK0.AdditiveInvariant.finrank`) followed by `n ↦ n • w`. -/
def finrankMul (w : ℂ) (hw : 0 < w.arg) :
    StabilityFunction.{u} (FGModuleCat.{v} k) where
  centralCharge :=
    (zmultiplesHom ℂ w).comp (AbelianK0.lift (AbelianK0.AdditiveInvariant.finrank k))
  arg_pos V h := by
    have : Nontrivial V := not_subsingleton_iff_nontrivial.1
      (fun hs ↦ h (FGModuleCat.isZero_iff_subsingleton.2 hs))
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AbelianK0.lift_of,
      AbelianK0.AdditiveInvariant.finrank_obj, zmultiplesHom_apply, natCast_zsmul,
      nsmul_eq_mul]
    rwa [Complex.arg_natCast_mul Module.finrank_pos.ne']

variable {k} {w : ℂ} {hw : 0 < w.arg}

/-- The charge of `V` is `dim V · w`. -/
@[simp]
theorem finrankMul_centralCharge_of (V : FGModuleCat.{v} k) :
    (finrankMul k w hw).centralCharge (AbelianK0.of V) = Module.finrank k V * w := by
  simp [finrankMul]

/-- Every nonzero space has phase `arg w / π`. -/
theorem phase_finrankMul {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (finrankMul k w hw).phase V = w.arg / Real.pi := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1
    (fun hs ↦ hV (FGModuleCat.isZero_iff_subsingleton.2 hs))
  rw [StabilityFunction.phase_apply, finrankMul_centralCharge_of,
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

variable (k : Type u) [Field k]

/-- The finite-dimensional representations of the quiver `1 → 2`, the Kronecker quiver with one
arrow. -/
abbrev A2Rep : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))

/-- The simple representation `S₁` at the source. -/
def simpleSrc : A2Rep k where
  obj := simpleRep k (Quiver.Kronecker Unit) src
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj src)

/-- The simple representation `S₂` at the target. -/
def simpleTgt : A2Rep k where
  obj := simpleRep k (Quiver.Kronecker Unit) tgt
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj tgt)

/-- The projective representation `P₁` at the source. -/
def projSrc : A2Rep k where
  obj := indecProjRep k (Quiver.Kronecker Unit) src
  property := isFinDim_iff.mpr fun v ↦ by cases v <;> infer_instance

variable {k}

/-- The representation underlying `S₁` is the simple representation at the source. -/
theorem simpleSrc_obj : (simpleSrc k).obj = simpleRep k (Quiver.Kronecker Unit) src := (rfl)

/-- The representation underlying `S₂` is the simple representation at the target. -/
theorem simpleTgt_obj : (simpleTgt k).obj = simpleRep k (Quiver.Kronecker Unit) tgt := (rfl)

/-- The representation underlying `P₁` is the projective representation at the source. -/
theorem projSrc_obj : (projSrc k).obj = indecProjRep k (Quiver.Kronecker Unit) src := (rfl)

variable (k) in
/-- The inclusion `S₂ → P₁`. -/
private def simpleTgtToProjSrc : simpleTgt k ⟶ projSrc k :=
  ObjectProperty.homMk (kroneckerSimpleTgtToIndecProjRep k Unit)

variable (k) in
/-- The short exact sequence `0 → S₂ → P₁ → S₁ → 0`. -/
private def a2Sequence : ShortComplex (A2Rep k) :=
  ShortComplex.mk (X₃ := simpleSrc k) (simpleTgtToProjSrc k)
    (ObjectProperty.homMk (kroneckerARSequence k Unit).g)
    (by
      -- `(f ≫ g).hom` is `f.hom ≫ g.hom` and `(0 : M ⟶ N).hom` is `0` in `A2Rep k`, by `rfl`
      ext1
      exact (kroneckerARSequence k Unit).zero)

/-- The sequence `0 → S₂ → P₁ → S₁ → 0` is short exact. -/
private theorem shortExact_a2Sequence : (a2Sequence k).ShortExact :=
  -- `(a2Sequence k).map ι` and `kroneckerARSequence k Unit` have the same objects and maps:
  -- `ObjectProperty.ι_map` and `ObjectProperty.homMk_hom` are `rfl`
  (ShortExact.shortExact_map_iff (ObjectProperty.ι _)).1 (shortExact_kroneckerARSequence k Unit)

private instance : Mono (simpleTgtToProjSrc k) :=
  shortExact_a2Sequence.mono_f

/-- An object of `A2Rep k` whose representation is simple is simple. -/
private theorem simple_of_simple_obj {M : A2Rep k} (h : Simple M.obj) : Simple M :=
  have : Simple ((ObjectProperty.ι _).obj M) := by
    rw [ObjectProperty.ι_obj]
    exact h
  Functor.simple_of_simple_obj (ObjectProperty.ι _) M

instance : Simple (simpleSrc k) :=
  simple_of_simple_obj (by rw [simpleSrc_obj]; infer_instance)

instance : Simple (simpleTgt k) :=
  simple_of_simple_obj (by rw [simpleTgt_obj]; infer_instance)

/-- `S₁` has dimension vector `(1, 0)`. -/
theorem dimVector_simpleSrc : dimVector (simpleSrc k).obj = Pi.single src 1 := by
  rw [simpleSrc_obj, dimVector_simpleRep]

/-- `S₂` has dimension vector `(0, 1)`. -/
theorem dimVector_simpleTgt : dimVector (simpleTgt k).obj = Pi.single tgt 1 := by
  rw [simpleTgt_obj, dimVector_simpleRep]

/-- `P₁` has dimension vector `(1, 1)`. -/
theorem dimVector_projSrc (i : Quiver.Kronecker Unit) : dimVector (projSrc k).obj i = 1 := by
  rw [projSrc_obj, dimVector_indecProjRep]
  cases i
  · exact Nat.card_unique
  · rw [Nat.card_congr Quiver.Kronecker.pathEquivArrow, Nat.card_unique]

/-- `P₁` is nonzero. -/
theorem not_isZero_projSrc : ¬ IsZero (projSrc k) := fun h ↦
  Simple.not_isZero (simpleTgt k) (h.of_mono (simpleTgtToProjSrc k))

/-- A subrepresentation of `P₁` has dimension at the source at most its dimension at the target. -/
theorem dimVector_src_le_tgt_of_mono {Y : A2Rep k} (i : Y ⟶ projSrc k) [Mono i] :
    dimVector Y.obj src ≤ dimVector Y.obj tgt := by
  have : Mono i.hom := by simpa using (ObjectProperty.ι _).map_mono i
  have hi (v) : Function.Injective (i.hom.app v).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hP : Function.Injective ((projSrc k).obj.map (arrowPath ())).hom := by
    rw [projSrc_obj]
    exact indecProjRep_map_arrowPath_injective ()
  have hY : Function.Injective (Y.obj.map (arrowPath ())).hom := by
    refine Function.Injective.of_comp (f := (i.hom.app tgt).hom) ?_
    rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp, i.hom.naturality, ModuleCat.hom_comp,
      LinearMap.coe_comp]
    exact hP.comp (hi _)
  have : FiniteDimensional k (Y.obj.obj ((Paths.of _).obj tgt)) := isFinDim_iff.mp Y.property _
  rw [dimVector_apply, dimVector_apply]
  exact LinearMap.finrank_le_finrank_of_injective hY

variable (k) in
/-- The stability function `Z(M) = d₁ z₁ + d₂ z₂` on representations of dimension vector
`(d₁, d₂)`, for `z₁` and `z₂` in the open upper half-plane: the dimension vector on `K₀`
(`TauCeti.quiverRepDimensionVectorK0`) followed by `d ↦ d₁ • z₁ + d₂ • z₂`. -/
def a2Charge (z₁ z₂ : ℂ) (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) :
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
      ExactK0.ofLE_of, quiverRepDimensionVectorK0_of, AddMonoidHom.add_apply,
      Pi.evalAddMonoidHom_apply, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    apply Complex.arg_pos_of_im_pos
    have hd : dimVector M.obj ≠ 0 := fun h ↦ hM (IsZero.of_full_of_faithful_of_isZero
      (ObjectProperty.ι _) M (by
        rw [ObjectProperty.ι_obj]
        exact isZero_of_dimVector_eq_zero (fun i ↦ isFinDim_iff.mp M.property _) h))
    have ha : dimVector M.obj src ≠ 0 ∨ dimVector M.obj tgt ≠ 0 := by
      by_contra! h
      exact hd (funext fun i ↦ by cases i; exacts [h.1, h.2])
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero]
    have h₁' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (dimVector M.obj src)) h₁.le
    have h₂' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (dimVector M.obj tgt)) h₂.le
    rcases ha with h | h
    · linarith [mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h)) h₁]
    · linarith [mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h)) h₂]

variable {z₁ z₂ : ℂ} {h₁ : 0 < z₁.im} {h₂ : 0 < z₂.im}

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
  rw [a2Charge_centralCharge_of, dimVector_simpleSrc]
  simp

/-- The charge of `S₂` is `z₂`. -/
@[simp high]
theorem a2Charge_centralCharge_simpleTgt :
    (a2Charge k z₁ z₂ h₁ h₂).centralCharge (AbelianK0.of (simpleTgt k)) = z₂ := by
  rw [a2Charge_centralCharge_of, dimVector_simpleTgt]
  simp

/-- The charge of `P₁` is `z₁ + z₂`. -/
@[simp high]
theorem a2Charge_centralCharge_projSrc :
    (a2Charge k z₁ z₂ h₁ h₂).centralCharge (AbelianK0.of (projSrc k)) = z₁ + z₂ := by
  rw [a2Charge_centralCharge_of, dimVector_projSrc, dimVector_projSrc]
  simp

/-- `S₁` has phase `arg z₁ / π`. -/
theorem phase_a2Charge_simpleSrc :
    (a2Charge k z₁ z₂ h₁ h₂).phase (simpleSrc k) = z₁.arg / Real.pi := by
  simp

/-- `S₂` has phase `arg z₂ / π`. -/
theorem phase_a2Charge_simpleTgt :
    (a2Charge k z₁ z₂ h₁ h₂).phase (simpleTgt k) = z₂.arg / Real.pi := by
  simp

/-- `P₁` has phase `arg (z₁ + z₂) / π`. -/
theorem phase_a2Charge_projSrc :
    (a2Charge k z₁ z₂ h₁ h₂).phase (projSrc k) = (z₁ + z₂).arg / Real.pi := by
  simp

variable (k) in
/-- The stability function with `Z(S₁) = -1 + i` and `Z(S₂) = 1 + i`. -/
def stableCharge : StabilityFunction.{u} (A2Rep k) :=
  a2Charge k (-1 + Complex.I) (1 + Complex.I) (by simp) (by simp)

/-- `stableCharge` is `a2Charge` at `z₁ = -1 + i`, `z₂ = 1 + i`. -/
theorem stableCharge_def :
    stableCharge k = a2Charge k (-1 + Complex.I) (1 + Complex.I) (by simp) (by simp) := (rfl)

variable (k) in
/-- The stability function with `Z(S₁) = 1 + i` and `Z(S₂) = -1 + i`. -/
def exchangedCharge : StabilityFunction.{u} (A2Rep k) :=
  a2Charge k (1 + Complex.I) (-1 + Complex.I) (by simp) (by simp)

/-- `exchangedCharge` is `a2Charge` at `z₁ = 1 + i`, `z₂ = -1 + i`. -/
theorem exchangedCharge_def :
    exchangedCharge k = a2Charge k (1 + Complex.I) (-1 + Complex.I) (by simp) (by simp) := (rfl)

/-- **`Z(S₁) = -1 + i`, `Z(S₂) = 1 + i`: `φ(S₂) = 1/4`, `φ(P₁) = 1/2`, `φ(S₁) = 3/4`.** -/
theorem phase_stableCharge :
    (stableCharge k).phase (simpleTgt k) = 1 / 4 ∧
      (stableCharge k).phase (projSrc k) = 1 / 2 ∧
      (stableCharge k).phase (simpleSrc k) = 3 / 4 := by
  rw [stableCharge_def, phase_a2Charge_simpleTgt, phase_a2Charge_projSrc,
    phase_a2Charge_simpleSrc]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos (by simp)] <;>
    norm_num [Real.arctan_one] <;> field_simp <;> ring

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: `φ(S₁) = 1/4`, `φ(P₁) = 1/2`, `φ(S₂) = 3/4`.** -/
theorem phase_exchangedCharge :
    (exchangedCharge k).phase (simpleSrc k) = 1 / 4 ∧
      (exchangedCharge k).phase (projSrc k) = 1 / 2 ∧
      (exchangedCharge k).phase (simpleTgt k) = 3 / 4 := by
  obtain ⟨h₂, hP, h₁⟩ := phase_stableCharge (k := k)
  simp only [stableCharge_def, exchangedCharge_def, phase_a2Charge_simpleSrc,
    phase_a2Charge_simpleTgt, phase_a2Charge_projSrc] at h₂ hP h₁ ⊢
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
    (cokernelCompIsIso (⊤ : Subobject _).arrow _).symm ≪≫
    cokernelIsoOfEq ((Subobject.ofLE_arrow _).trans
      (Subobject.underlyingIso_hom_comp_eq_mk (simpleTgtToProjSrc k)).symm) ≪≫
    cokernelEpiComp (simpleTgtToProjSrc k) _ ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso
      (have := (shortExact_a2Sequence (k := k)).epi_g; shortExact_a2Sequence.exact.gIsCokernel)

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

/-- The steps of the filtration `0 ⊂ S₂ ⊂ P₁` are those of `chainProjSrc`. -/
private theorem hnFiltrationProjSrc_chain : (hnFiltrationProjSrc k).chain = chainProjSrc k := (rfl)

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: every Harder–Narasimhan filtration of `P₁` is
`0 ⊂ S₂ ⊂ P₁`**: it has two factors, its first step is a copy of `S₂` in `P₁`, and its factors are
isomorphic to `S₂` and `S₁`. -/
theorem hnFiltration_projSrc (F : (exchangedCharge k).HNFiltration (projSrc k)) :
    F.n = 2 ∧ (∃ (f : simpleTgt k ⟶ projSrc k) (_ : Mono f), F.chain 1 = Subobject.mk f) ∧
      Nonempty (F.factor 0 ≅ simpleTgt k) ∧ Nonempty (F.factor 1 ≅ simpleSrc k) := by
  obtain rfl := Subsingleton.elim F (hnFiltrationProjSrc k)
  refine ⟨hnFiltrationProjSrc_n, ⟨simpleTgtToProjSrc k, inferInstance, ?_⟩, ⟨factorZeroIso⟩,
    ⟨factorOneIso⟩⟩
  simp [hnFiltrationProjSrc_chain, chainProjSrc]

end A2

end TauCeti.Examples.StabilityFunction
