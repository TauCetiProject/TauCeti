/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.TameUnipotent
public import TauCeti.RepresentationTheory.Langlands.ContinuousParameter.Padic
public import TauCeti.RepresentationTheory.Langlands.ContinuousParameter.Weil
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed

/-!
# Checks for Weil parameters over a topological ring

* Over `ℂ` the matrix coordinate of a Weil parameter for `GL_n` takes finitely many values on
  inertia.
* Over `ℚ_ℓ`, with `ℓ` different from the residue characteristic, the unipotent tame homomorphism
  `σ ↦ [[1, c t_ℓ(σ)], [0, 1]]` with `c ≠ 0`, extended by `Frob ↦ diag(q, 1)`, is a Weil parameter
  for `GL₂` that takes infinitely many values on inertia. It is an L-parameter in the sense of
  Fargues and Scholze.
-/

public section

noncomputable section

open CategoryTheory TauCeti.ClassFieldTheory TauCeti.GeneralLinear TauCeti.Langlands WithConv
open _root_.ValuativeRel

namespace TauCeti.Examples

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A Weil parameter over `ℂ` for `GL_n`, with any Galois action with open kernel, takes finitely
many values on inertia. -/
example (n : ℕ) {ρ : Field.absoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ n)}
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup F))) (φ : WeilParameter ρ ℂ) :
    (Set.range fun τ : inertiaSubgroup F ↦ (φ (inertiaToWeil F τ)).left).Finite := by
  -- The operator norm makes `M_n(ℂ)` a normed algebra.
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have : NormSMulClass ℤ (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨fun z M ↦ by rw [← Int.cast_smul_eq_zsmul ℂ, norm_smul, Complex.norm_intCast, Int.norm_eq_abs]⟩
  exact φ.finite_range_inertia (σ := ρ.comp (weilToAbsolute F))
    (hρ.preimage (continuous_weilToAbsolute F))
    ((pointsContinuousMulEquiv n).hasNoSmallSubgroups_iff.2 (hasNoSmallSubgroups_units _))

variable {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[F]))
  (e : PadicTateTwist ℓ (AlgebraicClosure F) ≃ₜ+ ℤ_[ℓ]) (c : ℚ_[ℓ])
  {f : WeilGroup F} (hf : IsArithFrobeniusLift F (weilToAbsolute F f))

/-- The unipotent tame homomorphism `W_F → GL₂(ℚ_ℓ)` as a Weil parameter over `ℚ_ℓ` for `GL₂` with
the trivial Galois action. -/
def tameUnipotentWeilParameter :
    WeilParameter (F := F) (1 : _ →* Aut (coordinateHopfAlgebra ℤ_[ℓ] 2)) ℚ_[ℓ] :=
  (ContinuousParameter.equivContinuousMonoidHom (MonoidHom.one_comp _)).symm
    ((pointsContinuousMulEquiv 2).symm.toContinuousMonoidHom.comp
      (tameUnipotentParameter hℓ e c hf))

theorem tameUnipotentWeilParameter_left (w : WeilGroup F) :
    (tameUnipotentWeilParameter hℓ e c hf w).left =
      (pointsMulEquiv 2).symm (tameUnipotentParameter hℓ e c hf w) := by
  simp [tameUnipotentWeilParameter]

variable {c}

/-- For `c ≠ 0` the unipotent tame Weil parameter takes infinitely many values on inertia. -/
theorem infinite_range_tameUnipotentWeilParameter_inertia (hc : c ≠ 0) :
    (Set.range fun τ : inertiaSubgroup F ↦
      (tameUnipotentWeilParameter hℓ e c hf (inertiaToWeil F τ)).left).Infinite := by
  simp only [tameUnipotentWeilParameter_left]
  rw [Set.range_comp' (pointsMulEquiv 2).symm]
  exact (infinite_range_tameUnipotentParameter_comp_inertiaToWeil hℓ e hf hc).image
    (pointsMulEquiv 2).symm.injective.injOn

/-- The unipotent tame Weil parameter comes from an L-parameter in the sense of Fargues and Scholze,
which is defined without the topology of `ℚ_ℓ`. -/
example : ∃ φ : LParameter (1 : _ →* Aut (coordinateHopfAlgebra ℤ_[ℓ] 2))
      (⟨weilToAbsolute F, continuous_weilToAbsolute F⟩ : WeilGroup F →ₜ* _) ℚ_[ℓ],
    ∀ w, φ w = (pointsMulEquiv 2).symm (tameUnipotentParameter hℓ e c hf w) :=
  ⟨LParameter.continuousParameterEquiv.symm (tameUnipotentWeilParameter hℓ e c hf), fun w ↦
    (LParameter.continuousParameterEquiv_symm_apply _ w).trans
      (tameUnipotentWeilParameter_left hℓ e c hf w)⟩

end TauCeti.Examples
