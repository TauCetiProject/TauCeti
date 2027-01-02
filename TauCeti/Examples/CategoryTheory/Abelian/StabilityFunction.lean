/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.FiniteDimensionalVectorSpace
public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNFiltration
public import TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Representation
public import TauCeti.RepresentationTheory.Quiver.Representation.StabilityFunction
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction
import TauCeti.Examples.CategoryTheory.Abelian.WeakStabilityFunction.Basic

/-!
# Checks: stability functions

* On finite-dimensional vector spaces, `Z = i·dim` makes every nonzero space semistable of phase
  `1/2` (`isSemistable_iFinrank`), and `Z = -dim` makes every nonzero space semistable of phase `1`
  (`isSemistable_negFinrank`). Both are of the form `Z(V) = dim V · w` with `0 < arg w`
  (`CategoryTheory.StabilityFunction.finrankMul`).
* The charge `Z([V]) = (Module.finrank R V : ℂ)` is not a stability function
  (`not_exists_centralCharge_eq_finrank`), on finitely generated modules over any Noetherian ring
  `R`, in any universe in which the ring is small. Nor is it a weak stability function
  (`TauCeti.Examples.WeakStabilityFunction.not_exists_centralCharge_eq_finrank`).
* On finite-dimensional representations of the quiver `1 → 2` (`TauCeti.Quiver.Kronecker Unit`, the
  generalized Kronecker quiver with `Unit` as the type of arrows), two complex numbers
  `z₁` and `z₂` of positive argument give the stability function `Z(M) = d₁ z₁ + d₂ z₂`, for a
  representation `M` with dimension vector `(d₁, d₂)` (`TauCeti.quiverRepStabilityFunction`). So
  `Z(S₁) = z₁` and `Z(S₂) = z₂` for the simple representations `S₁` and `S₂` at the source and the
  target (`TauCeti.simpleFinDimRep`). Write `P₁` for the projective at the source
  (`TauCeti.indecProjFinDimRep`), with dimension vector `(1, 1)`.
* For `Z(S₁) = -1 + i` and `Z(S₂) = 1 + i` (`stableCharge`), the phases are
  `φ(S₂) = 1/4 < φ(P₁) = 1/2 < φ(S₁) = 3/4` (`phase_stableCharge`), and `P₁` is semistable
  (`isSemistable_stableCharge_projSrc`): a subrepresentation of `P₁` has `d₁ ≤ d₂`
  (`TauCeti.dimVector_le_dimVector_of_mono_indecProjFinDimRep`).
* With the values exchanged (`exchangedCharge`), `S₂ ⊂ P₁` has phase `3/4 > 1/2 = φ(P₁)`, so `P₁`
  is not semistable (`not_isSemistable_exchangedCharge_projSrc`). Its Harder–Narasimhan filtration
  is `0 ⊂ S₂ ⊂ P₁` (`hnFiltrationProjSrc`, from
  `CategoryTheory.Abelian.HNFiltration.ofShortExact`): every Harder–Narasimhan filtration of `P₁`
  has two factors, its first step is the image of the inclusion `S₂ → P₁`
  (`TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`), and its factors are isomorphic to `S₂` and `S₁`
  (`hnFiltration_projSrc_n_chain_factors`).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.Quiver.Kronecker

namespace TauCeti.Examples.StabilityFunction

universe w u v

/-! ### Finitely generated modules and vector spaces -/

section VectorSpace

section Ring

variable (R : Type u) [Ring R] [IsNoetherianRing R] [Small.{v} R]

/-- **The charge `Z([V]) = (Module.finrank R V : ℂ)` is not a stability function** on finitely
generated modules `V` over a Noetherian ring `R`, in any universe `v` in which `R` is small, in
particular on finite-dimensional vector spaces. For weak stability functions this is
`TauCeti.Examples.WeakStabilityFunction.not_exists_centralCharge_eq_finrank`. -/
theorem not_exists_centralCharge_eq_finrank :
    ¬ ∃ Z : StabilityFunction.{u} (FGModuleCat.{v} R),
      ∀ V : FGModuleCat.{v} R, Z.centralCharge (AbelianK0.of V) = Module.finrank R V :=
  fun ⟨Z, hZ⟩ ↦ Examples.WeakStabilityFunction.not_exists_centralCharge_eq_finrank R
    ⟨Z.toWeakStabilityFunction, fun V ↦ by
      rw [StabilityFunction.toWeakStabilityFunction_centralCharge, hZ]⟩

end Ring

variable {k : Type u} [DivisionRing k]

variable (k) in
/-- **`Z = i·dim` is a stability function** on finite-dimensional vector spaces. -/
def iFinrank : StabilityFunction.{u} (FGModuleCat.{v} k) :=
  .finrankMul k Complex.I (by simp [Real.pi_pos])

/-- `Z = i·dim` is `CategoryTheory.StabilityFunction.finrankMul` at `w = i`. -/
@[simp]
theorem iFinrank_def : iFinrank k = .finrankMul k Complex.I (by simp [Real.pi_pos]) := (rfl)

/-- **`Z = i·dim`: every nonzero space is semistable of phase `1/2`.** -/
theorem isSemistable_iFinrank {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (iFinrank k).IsSemistable V ∧ (iFinrank k).phase V = 1 / 2 := by
  rw [iFinrank_def, StabilityFunction.phase_finrankMul hV, Complex.arg_I]
  exact ⟨StabilityFunction.isSemistable_finrankMul hV, by field_simp⟩

variable (k) in
/-- **`Z = -dim` is a stability function** on finite-dimensional vector spaces. -/
def negFinrank : StabilityFunction.{u} (FGModuleCat.{v} k) :=
  .finrankMul k (-1) (by simp [Real.pi_pos])

/-- `Z = -dim` is `CategoryTheory.StabilityFunction.finrankMul` at `w = -1`. -/
@[simp]
theorem negFinrank_def : negFinrank k = .finrankMul k (-1) (by simp [Real.pi_pos]) := (rfl)

/-- **`Z = -dim`: every nonzero space is semistable of phase `1`.** -/
theorem isSemistable_negFinrank {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (negFinrank k).IsSemistable V ∧ (negFinrank k).phase V = 1 := by
  rw [negFinrank_def, StabilityFunction.phase_finrankMul hV, Complex.arg_neg_one,
    div_self Real.pi_ne_zero]
  exact ⟨StabilityFunction.isSemistable_finrankMul hV, rfl⟩

end VectorSpace

/-! ### The quiver `1 → 2` -/

section A2

variable {k : Type u} [Field k]

variable (k) in
/-- The stability function with `Z(S₁) = -1 + i` and `Z(S₂) = 1 + i`. -/
def stableCharge : StabilityFunction.{u}
    (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))) :=
  quiverRepStabilityFunction k _ (fun | .src => -1 + Complex.I | .tgt => 1 + Complex.I)
    fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp)

/-- `stableCharge k` is `TauCeti.quiverRepStabilityFunction` at `z₁ = -1 + i` and `z₂ = 1 + i`. -/
theorem stableCharge_def : stableCharge k =
    quiverRepStabilityFunction k _ (fun | .src => -1 + Complex.I | .tgt => 1 + Complex.I)
      fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp) := (rfl)

/-- The charge of a representation of dimension vector `(d₁, d₂)` is `d₁ (-1 + i) + d₂ (1 + i)`. -/
@[simp]
theorem stableCharge_centralCharge_of
    (M : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))) :
    (stableCharge k).centralCharge (AbelianK0.of M) =
      dimVector M.obj src * (-1 + Complex.I) + dimVector M.obj tgt * (1 + Complex.I) := by
  rw [stableCharge_def, quiverRepStabilityFunction_centralCharge_of, Quiver.Kronecker.sum_univ]

variable (k) in
/-- The stability function with `Z(S₁) = 1 + i` and `Z(S₂) = -1 + i`. -/
def exchangedCharge : StabilityFunction.{u}
    (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))) :=
  quiverRepStabilityFunction k _ (fun | .src => 1 + Complex.I | .tgt => -1 + Complex.I)
    fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp)

/-- `exchangedCharge k` is `TauCeti.quiverRepStabilityFunction` at `z₁ = 1 + i` and
`z₂ = -1 + i`. -/
theorem exchangedCharge_def : exchangedCharge k =
    quiverRepStabilityFunction k _ (fun | .src => 1 + Complex.I | .tgt => -1 + Complex.I)
      fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp) := (rfl)

/-- The charge of a representation of dimension vector `(d₁, d₂)` is `d₁ (1 + i) + d₂ (-1 + i)`. -/
@[simp]
theorem exchangedCharge_centralCharge_of
    (M : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker Unit))) :
    (exchangedCharge k).centralCharge (AbelianK0.of M) =
      dimVector M.obj src * (1 + Complex.I) + dimVector M.obj tgt * (-1 + Complex.I) := by
  rw [exchangedCharge_def, quiverRepStabilityFunction_centralCharge_of, Quiver.Kronecker.sum_univ]

/-- Objects `A`, `B` and `E` of the charges `1 + i`, `-1 + i` and their sum `2i` have the phases
`1/4`, `3/4` and `1/2`. -/
private lemma phase_eq_of_centralCharge_eq {C : Type u} [Category.{v} C] [Abelian C]
    [EssentiallySmall.{w} C] (Z : StabilityFunction C) {A B E : C}
    (hA : Z.centralCharge (AbelianK0.of A) = 1 + Complex.I)
    (hB : Z.centralCharge (AbelianK0.of B) = -1 + Complex.I)
    (hE : Z.centralCharge (AbelianK0.of E) =
      Z.centralCharge (AbelianK0.of A) + Z.centralCharge (AbelianK0.of B)) :
    Z.phase A = 1 / 4 ∧ Z.phase E = 1 / 2 ∧ Z.phase B = 3 / 4 := by
  have h : Real.arctan ((-1 + Complex.I).re / (-1 + Complex.I).im) = -(Real.pi / 4) := by
    simp [Real.arctan_neg]
  have h' : (-1 + Complex.I).arg = 3 * Real.pi / 4 := by
    rw [Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos (by simp), h]
    ring
  have h'' : (1 + Complex.I + (-1 + Complex.I)).arg = Real.pi / 2 := by
    rw [show 1 + Complex.I + (-1 + Complex.I) = 2 * Complex.I by ring]
    simp
  simp [StabilityFunction.phase_apply, hE, hA, hB, h', h'', Complex.arg_one_add_I,
    div_right_comm _ _ Real.pi]

/-- **`Z(S₁) = -1 + i`, `Z(S₂) = 1 + i`: `φ(S₂) = 1/4`, `φ(P₁) = 1/2`, `φ(S₁) = 3/4`.** -/
theorem phase_stableCharge :
    (stableCharge k).phase (simpleFinDimRep k _ tgt) = 1 / 4 ∧
      (stableCharge k).phase (indecProjFinDimRep k _ src) = 1 / 2 ∧
      (stableCharge k).phase (simpleFinDimRep k _ src) = 3 / 4 :=
  phase_eq_of_centralCharge_eq _ (by simp) (by simp) (by simp [add_comm])

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: `φ(S₁) = 1/4`, `φ(P₁) = 1/2`, `φ(S₂) = 3/4`.** -/
theorem phase_exchangedCharge :
    (exchangedCharge k).phase (simpleFinDimRep k _ src) = 1 / 4 ∧
      (exchangedCharge k).phase (indecProjFinDimRep k _ src) = 1 / 2 ∧
      (exchangedCharge k).phase (simpleFinDimRep k _ tgt) = 3 / 4 :=
  phase_eq_of_centralCharge_eq _ (by simp) (by simp) (by simp)

/-- **`Z(S₁) = -1 + i`, `Z(S₂) = 1 + i`: `P₁` is semistable.** -/
theorem isSemistable_stableCharge_projSrc :
    (stableCharge k).IsSemistable (indecProjFinDimRep k _ src) := by
  refine ⟨not_isZero_indecProjFinDimRep, fun Y i _ hY ↦ ?_⟩
  rw [StabilityFunction.phase_le_iff_determinant _ hY not_isZero_indecProjFinDimRep]
  -- `Z(P₁) = 2i`, so the determinant is `2 (d₂ - d₁)` for `Y` of dimension vector `(d₁, d₂)`
  simpa using dimVector_le_dimVector_of_mono_indecProjFinDimRep (arrowPath ()) i

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: `P₁` is not semistable**, destabilized by `S₂ ⊂ P₁`, of
phase `3/4 > 1/2`. -/
theorem not_isSemistable_exchangedCharge_projSrc :
    ¬ (exchangedCharge k).IsSemistable (indecProjFinDimRep k _ src) := fun h ↦ by
  have := h.phase_le_of_mono (simpleTgtToProjSrc k Unit) (Simple.not_isZero _)
  rw [phase_exchangedCharge.2.1, phase_exchangedCharge.2.2] at this
  norm_num at this

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: the phases of `S₁` and `S₂` in filtrations.** Every factor
of a Harder–Narasimhan filtration of `S₁` has smaller phase than every factor of one of `S₂`. -/
theorem phase_factor_simpleSrc_lt_phase_factor_simpleTgt
    (F : (exchangedCharge k).HNFiltration (simpleFinDimRep k _ tgt))
    (G : (exchangedCharge k).HNFiltration (simpleFinDimRep k _ src)) :
    ∀ i < F.n, ∀ j < G.n,
      (exchangedCharge k).phase (G.factor j) < (exchangedCharge k).phase (F.factor i) :=
  fun _ hi _ hj ↦ by
    rw [F.phase_factor_eq_of_isSemistable ((exchangedCharge k).isSemistable_of_simple _) hi,
      G.phase_factor_eq_of_isSemistable ((exchangedCharge k).isSemistable_of_simple _) hj,
      phase_exchangedCharge.1, phase_exchangedCharge.2.2]
    norm_num

variable (k) in
/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: the Harder–Narasimhan filtration `0 ⊂ S₂ ⊂ P₁`**, made of
the simple representations `S₂` and `S₁` along the short exact sequence `0 → S₂ → P₁ → S₁ → 0`. -/
def hnFiltrationProjSrc : (exchangedCharge k).HNFiltration (indecProjFinDimRep k _ src) :=
  .ofShortExact (shortExact_simpleTgtToProjSrc_indecProjFinDimRepToSimple k Unit)
    (.single ((exchangedCharge k).isSemistable_of_simple _))
    (.single ((exchangedCharge k).isSemistable_of_simple _))
    (ObjectProperty.HomVanishing.phase_eq_of_iso _)
    (phase_factor_simpleSrc_lt_phase_factor_simpleTgt _ _)

/-- `hnFiltrationProjSrc k` is `CategoryTheory.Abelian.HNFiltration.ofShortExact` for the sequence
`0 → S₂ → P₁ → S₁ → 0` and the filtrations of `S₂` and `S₁` with one factor. -/
theorem hnFiltrationProjSrc_def :
    hnFiltrationProjSrc k =
      .ofShortExact (shortExact_simpleTgtToProjSrc_indecProjFinDimRepToSimple k Unit)
        (.single ((exchangedCharge k).isSemistable_of_simple _))
        (.single ((exchangedCharge k).isSemistable_of_simple _))
        (ObjectProperty.HomVanishing.phase_eq_of_iso _)
        (phase_factor_simpleSrc_lt_phase_factor_simpleTgt _ _) := (rfl)

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: every Harder–Narasimhan filtration of `P₁` is
`0 ⊂ S₂ ⊂ P₁`**: it has two factors, its first step is the image of the inclusion `S₂ → P₁`, and
its factors are isomorphic to `S₂` and `S₁`. -/
theorem hnFiltration_projSrc_n_chain_factors
    (F : (exchangedCharge k).HNFiltration (indecProjFinDimRep k _ src)) :
    F.n = 2 ∧ F.chain 1 = Subobject.mk (simpleTgtToProjSrc k Unit) ∧
      Nonempty (F.factor 0 ≅ simpleFinDimRep k _ tgt) ∧
      Nonempty (F.factor 1 ≅ simpleFinDimRep k _ src) := by
  -- Harder–Narasimhan filtrations are unique, by
  -- `CategoryTheory.Abelian.HNFiltration.instSubsingleton`.
  obtain rfl := (Subsingleton.elim F _).trans hnFiltrationProjSrc_def
  refine ⟨by simp, ?_, ⟨?_⟩, ⟨?_⟩⟩
  · rw [Abelian.HNFiltration.ofShortExact_chain_of_le _ _ _ _ _ (by simp),
      Abelian.HNFiltration.single_chain_succ, Subobject.map_top]
  · exact Abelian.HNFiltration.ofShortExactFactorIsoOfLT _ _ _ _ _ (by simp) ≪≫
      Abelian.HNFiltration.factorZeroIso _ (by simp)
  · exact Abelian.HNFiltration.ofShortExactFactorIsoAdd _ _ _ _ _ (by simp) ≪≫
      Abelian.HNFiltration.factorZeroIso _ (by simp)

end A2

end TauCeti.Examples.StabilityFunction
