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
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction
import TauCeti.Examples.CategoryTheory.Abelian.WeakStabilityFunction
import TauCeti.Order.TwoStepFiltration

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
* On finite-dimensional representations of the quiver `1 → 2`
  (`TauCeti.Quiver.Kronecker.FinDimRep`, with `Unit` as the type of arrows), two complex numbers
  `z₁` and `z₂` of positive argument give the stability function `Z(M) = d₁ z₁ + d₂ z₂`, for a
  representation `M` with dimension vector `(d₁, d₂)` (`TauCeti.quiverRepStabilityFunction`). So
  `Z(S₁) = z₁` and `Z(S₂) = z₂` for the simple representations `S₁` and `S₂` at the source and the
  target. Write `P₁` for the projective at the source, with dimension vector `(1, 1)`.
* For `Z(S₁) = -1 + i` and `Z(S₂) = 1 + i` (`stableCharge`), the phases are
  `φ(S₂) = 1/4 < φ(P₁) = 1/2 < φ(S₁) = 3/4` (`phase_stableCharge`), and `P₁` is semistable
  (`isSemistable_stableCharge_projSrc`): a subrepresentation of `P₁` has `d₁ ≤ d₂`
  (`TauCeti.Quiver.Kronecker.dimVector_src_le_tgt_of_mono_projSrc`).
* With the values exchanged (`exchangedCharge`), `S₂ ⊂ P₁` has phase `3/4 > 1/2 = φ(P₁)`, so `P₁`
  is not semistable (`not_isSemistable_exchangedCharge_projSrc`). Its Harder–Narasimhan filtration
  is `0 ⊂ S₂ ⊂ P₁` (`hnFiltrationProjSrc`, with steps `hnFiltrationProjSrc_chain_one` and
  `hnFiltrationProjSrc_chain_add_two`): every Harder–Narasimhan filtration of `P₁` has two
  factors, its first step is the image of the inclusion `S₂ → P₁`
  (`TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`), and its factors are isomorphic to `S₂` and `S₁`
  (`hnFiltration_projSrc_n_chain_factors`).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.Quiver.Kronecker

namespace TauCeti.Examples.StabilityFunction

universe u v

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
def stableCharge : StabilityFunction.{u} (FinDimRep k Unit) :=
  quiverRepStabilityFunction k _ (fun | .src => -1 + Complex.I | .tgt => 1 + Complex.I)
    fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp)

/-- `stableCharge k` is `TauCeti.quiverRepStabilityFunction` at `z₁ = -1 + i` and `z₂ = 1 + i`. -/
theorem stableCharge_def : stableCharge k =
    quiverRepStabilityFunction k _ (fun | .src => -1 + Complex.I | .tgt => 1 + Complex.I)
      fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp) := (rfl)

/-- The charge of a representation of dimension vector `(d₁, d₂)` is `d₁ (-1 + i) + d₂ (1 + i)`. -/
@[simp]
theorem stableCharge_centralCharge_of (M : FinDimRep k Unit) :
    (stableCharge k).centralCharge (AbelianK0.of M) =
      dimVector M.obj src * (-1 + Complex.I) + dimVector M.obj tgt * (1 + Complex.I) := by
  rw [stableCharge_def, quiverRepStabilityFunction_centralCharge_of, Quiver.Kronecker.sum_univ]

variable (k) in
/-- The stability function with `Z(S₁) = 1 + i` and `Z(S₂) = -1 + i`. -/
def exchangedCharge : StabilityFunction.{u} (FinDimRep k Unit) :=
  quiverRepStabilityFunction k _ (fun | .src => 1 + Complex.I | .tgt => -1 + Complex.I)
    fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp)

/-- `exchangedCharge k` is `TauCeti.quiverRepStabilityFunction` at `z₁ = 1 + i` and
`z₂ = -1 + i`. -/
theorem exchangedCharge_def : exchangedCharge k =
    quiverRepStabilityFunction k _ (fun | .src => 1 + Complex.I | .tgt => -1 + Complex.I)
      fun i ↦ by cases i <;> exact Complex.arg_pos_of_im_pos (by simp) := (rfl)

/-- The charge of a representation of dimension vector `(d₁, d₂)` is `d₁ (1 + i) + d₂ (-1 + i)`. -/
@[simp]
theorem exchangedCharge_centralCharge_of (M : FinDimRep k Unit) :
    (exchangedCharge k).centralCharge (AbelianK0.of M) =
      dimVector M.obj src * (1 + Complex.I) + dimVector M.obj tgt * (-1 + Complex.I) := by
  rw [exchangedCharge_def, quiverRepStabilityFunction_centralCharge_of, Quiver.Kronecker.sum_univ]

/-- **`Z(S₁) = -1 + i`, `Z(S₂) = 1 + i`: `φ(S₂) = 1/4`, `φ(P₁) = 1/2`, `φ(S₁) = 3/4`.** -/
theorem phase_stableCharge :
    (stableCharge k).phase (simpleTgt k Unit) = 1 / 4 ∧
      (stableCharge k).phase (projSrc k Unit) = 1 / 2 ∧
      (stableCharge k).phase (simpleSrc k Unit) = 3 / 4 := by
  -- the charges are `1 + i`, `2i` and `-1 + i`; `div_right_comm` cancels `π`
  simp [add_add_add_comm _ Complex.I, ← two_mul, div_right_comm _ _ Real.pi]

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: `φ(S₁) = 1/4`, `φ(P₁) = 1/2`, `φ(S₂) = 3/4`.** -/
theorem phase_exchangedCharge :
    (exchangedCharge k).phase (simpleSrc k Unit) = 1 / 4 ∧
      (exchangedCharge k).phase (projSrc k Unit) = 1 / 2 ∧
      (exchangedCharge k).phase (simpleTgt k Unit) = 3 / 4 := by
  -- the charges are `1 + i`, `2i` and `-1 + i`; `div_right_comm` cancels `π`
  simp [add_add_add_comm _ Complex.I, ← two_mul, div_right_comm _ _ Real.pi]

/-- **`Z(S₁) = -1 + i`, `Z(S₂) = 1 + i`: `P₁` is semistable.** -/
theorem isSemistable_stableCharge_projSrc : (stableCharge k).IsSemistable (projSrc k Unit) := by
  refine ⟨not_isZero_projSrc, fun Y i _ hY ↦ ?_⟩
  rw [StabilityFunction.phase_le_iff_determinant _ hY not_isZero_projSrc]
  -- `Z(P₁) = 2i`, so the determinant is `2 (d₂ - d₁)` for `Y` of dimension vector `(d₁, d₂)`
  simpa using dimVector_src_le_tgt_of_mono_projSrc i

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: `P₁` is not semistable**, destabilized by `S₂ ⊂ P₁`, of
phase `3/4 > 1/2`. -/
theorem not_isSemistable_exchangedCharge_projSrc :
    ¬ (exchangedCharge k).IsSemistable (projSrc k Unit) := fun h ↦ by
  have := h.phase_le_of_mono (simpleTgtToProjSrc k Unit) (Simple.not_isZero (simpleTgt k Unit))
  rw [phase_exchangedCharge.2.1, phase_exchangedCharge.2.2] at this
  norm_num at this

variable (k) in
/-- The steps `0 ⊂ S₂ ⊂ P₁ = P₁ = ⋯` of the filtration of `P₁`: the two-step filtration of the
subobject `S₂`, with its degree `0` at the step `1`. -/
private def chainProjSrc (i : ℕ) : Subobject (projSrc k Unit) :=
  twoStepFiltration (Subobject.mk (simpleTgtToProjSrc k Unit)) ((i : ℤ) - 1)

private theorem chainProjSrc_zero : chainProjSrc k 0 = ⊥ :=
  twoStepFiltration_of_neg _ (by simp)

private theorem chainProjSrc_one :
    chainProjSrc k 1 = Subobject.mk (simpleTgtToProjSrc k Unit) := by
  simp [chainProjSrc]

private theorem chainProjSrc_of_two_le {i : ℕ} (hi : 2 ≤ i) : chainProjSrc k i = ⊤ :=
  twoStepFiltration_of_pos _ (by omega)

private theorem monotone_chainProjSrc : Monotone (chainProjSrc k) := fun _ _ h ↦
  monotone_twoStepFiltration _ (by omega)

/-- The subobject `S₂` of `P₁` is the kernel of the projection `P₁ → S₁`. -/
private theorem mk_simpleTgtToProjSrc_eq_kernelSubobject :
    Subobject.mk (simpleTgtToProjSrc k Unit) = kernelSubobject (projSrcToSimpleSrc k Unit) :=
  (shortExact_simpleTgtToProjSrc_projSrcToSimpleSrc k Unit).exact.mk_f_eq_kernelSubobject

/-- The first factor `S₂ / 0` of `0 ⊂ S₂ ⊂ P₁` is the kernel `S₂` of `P₁ → S₁`. -/
private def factorZeroIso :
    cokernel (Subobject.ofLE (chainProjSrc k 0) (chainProjSrc k 1)
      (monotone_chainProjSrc zero_le_one)) ≅ simpleTgt k Unit :=
  cokernelOfLEKernelSubobjectIso (𝟙 _) (projSrcToSimpleSrc k Unit)
      (by rw [chainProjSrc_zero, eq_comm, Subobject.mk_eq_bot_iff_zero, kernel.ι_of_mono])
      (by rw [Category.id_comp, chainProjSrc_one, mk_simpleTgtToProjSrc_eq_kernelSubobject]) _ ≪≫
    (kernelSubobjectIso _).symm ≪≫
    Subobject.isoOfEqMk _ _ mk_simpleTgtToProjSrc_eq_kernelSubobject.symm

/-- The second factor `P₁ / S₂` of `0 ⊂ S₂ ⊂ P₁` is `S₁`, as `S₂` is the kernel of `P₁ → S₁`. -/
private def factorOneIso :
    cokernel (Subobject.ofLE (chainProjSrc k 1) (chainProjSrc k 2)
      (monotone_chainProjSrc one_le_two)) ≅ simpleSrc k Unit :=
  cokernelOfLEKernelSubobjectIso (projSrcToSimpleSrc k Unit) (0 : _ ⟶ simpleSrc k Unit)
      (chainProjSrc_one.trans mk_simpleTgtToProjSrc_eq_kernelSubobject)
      (by simp [chainProjSrc_of_two_le]) _ ≪≫
    kernelZeroIsoSource

variable (k) in
/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: the Harder–Narasimhan filtration `0 ⊂ S₂ ⊂ P₁`.** -/
def hnFiltrationProjSrc : (exchangedCharge k).HNFiltration (projSrc k Unit) where
  n := 2
  chain := chainProjSrc k
  chain_zero := chainProjSrc_zero
  monotone_chain := monotone_chainProjSrc
  chain_eq_top _ := chainProjSrc_of_two_le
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
    (hnFiltrationProjSrc k).chain 1 = Subobject.mk (simpleTgtToProjSrc k Unit) := by
  -- the chain of `hnFiltrationProjSrc k` is `chainProjSrc k`, by definition
  exact chainProjSrc_one

/-- The filtration `0 ⊂ S₂ ⊂ P₁` is `P₁` from step `2` on. -/
@[simp]
theorem hnFiltrationProjSrc_chain_add_two (i : ℕ) : (hnFiltrationProjSrc k).chain (i + 2) = ⊤ :=
  (hnFiltrationProjSrc k).chain_eq_top _ (by simp)

/-- **`Z(S₁) = 1 + i`, `Z(S₂) = -1 + i`: every Harder–Narasimhan filtration of `P₁` is
`0 ⊂ S₂ ⊂ P₁`**: it has two factors, its first step is the image of the inclusion `S₂ → P₁`, and
its factors are isomorphic to `S₂` and `S₁`. This follows from the uniqueness of
Harder–Narasimhan filtrations, `CategoryTheory.Abelian.HNFiltration.instSubsingleton`. -/
theorem hnFiltration_projSrc_n_chain_factors
    (F : (exchangedCharge k).HNFiltration (projSrc k Unit)) :
    F.n = 2 ∧ F.chain 1 = Subobject.mk (simpleTgtToProjSrc k Unit) ∧
      Nonempty (F.factor 0 ≅ simpleTgt k Unit) ∧ Nonempty (F.factor 1 ≅ simpleSrc k Unit) := by
  obtain rfl := Subsingleton.elim F (hnFiltrationProjSrc k)
  -- the factors of `hnFiltrationProjSrc k` are the sources of `factorZeroIso` and `factorOneIso`:
  -- its chain is `chainProjSrc k`, and `HNFiltration.factor` is an `abbrev`
  exact ⟨hnFiltrationProjSrc_n, hnFiltrationProjSrc_chain_one, ⟨factorZeroIso⟩, ⟨factorOneIso⟩⟩

end A2

end TauCeti.Examples.StabilityFunction
