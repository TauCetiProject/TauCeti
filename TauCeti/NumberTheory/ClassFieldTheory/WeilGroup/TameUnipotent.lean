/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Extension
public import TauCeti.NumberTheory.LocalField.Tame.Monodromy
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The unipotent tame parameter of `GL₂`

Let `K` be a nonarchimedean local field with residue field of order `q`, and let `ℓ` be a prime
different from the residue characteristic. Let `t_ℓ : I_K → ℤ_ℓ(1)` be the `ℓ`-adic tame character,
`e : ℤ_ℓ(1) ≃ ℤ_ℓ` a coordinate, `c ∈ ℚ_ℓ`, and `f` an arithmetic Frobenius lift. Since
`t_ℓ(f σ f⁻¹) = q t_ℓ(σ)`, there is a unique homomorphism `ρ : W_K → GL₂(ℚ_ℓ)` with

`ρ(σ) = [[1, c e(t_ℓ(σ))], [0, 1]]` for `σ ∈ I_K`, and `ρ(f) = [[q, 0], [0, 1]]`.

It is continuous for the `ℓ`-adic topology of `GL₂(ℚ_ℓ)`. Wild inertia acts trivially, but for
`c ≠ 0` the image of inertia is infinite. So `ρ` is not continuous for the discrete topology
of `GL₂(ℚ_ℓ)`, already on inertia: this parameter, for `c ≠ 0`, cannot be defined with discrete
coefficients.

## Main definitions

* `TauCeti.ClassFieldTheory.tameUnipotentParameter`: the continuous homomorphism `ρ`.

## Main results

* `TauCeti.ClassFieldTheory.tameUnipotentParameter_inertiaToWeil`,
  `TauCeti.ClassFieldTheory.tameUnipotentParameter_apply_self`: the values on inertia and at `f`.
* `TauCeti.ClassFieldTheory.infinite_range_tameUnipotentParameter_comp_inertiaToWeil`: the image of
  inertia is infinite.
* `TauCeti.ClassFieldTheory.not_isOpen_ker_tameUnipotentParameter_comp_inertiaToWeil`: the kernel
  on inertia is not open.
* `TauCeti.ClassFieldTheory.not_continuous_discrete_rng_tameUnipotentParameter`: `ρ` is not
  continuous for the discrete topology of `GL₂(ℚ_ℓ)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open Matrix Matrix.GeneralLinearGroup _root_.ValuativeRel
open scoped Topology

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime]
  (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (e : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₜ+ ℤ_[ℓ]) (c : ℚ_[ℓ])
  {f : WeilGroup K} (hf : IsArithFrobeniusLift K (weilToAbsolute K f))

/-- The unipotent tame parameter on inertia: the shears of entry the tame monodromy character. -/
private def tameUnipotentInertiaHom : inertiaSubgroup K →ₜ* GL (Fin 2) ℚ_[ℓ] :=
  ⟨(upperRightHom (R := ℚ_[ℓ])).toMonoidHom.comp (tameMonodromyCharacter K hℓ e c),
    continuous_upperRightHom.comp
      (continuous_toAdd.comp (continuous_tameMonodromyCharacter K hℓ e c))⟩

private theorem tameUnipotentInertiaHom_apply (σ : inertiaSubgroup K) :
    tameUnipotentInertiaHom hℓ e c σ =
      upperRightHom (tameMonodromyCharacter K hℓ e c σ).toAdd :=
  (rfl)

/-- **The unipotent tame parameter of `GL₂`**: the continuous homomorphism `ρ : W_K →ₜ* GL₂(ℚ_ℓ)`
with `ρ(σ) = [[1, c e(t_ℓ(σ))], [0, 1]]` for `σ` in inertia and `ρ(f) = diag(q, 1)` for the chosen
arithmetic Frobenius lift `f`. -/
def tameUnipotentParameter : WeilGroup K →ₜ* GL (Fin 2) ℚ_[ℓ] :=
  weilGroupLift hf (tameUnipotentInertiaHom hℓ e c)
    (GeneralLinearGroup.diagonal
      ![Units.mk0 (Nat.card 𝓀[K] : ℚ_[ℓ]) (Nat.cast_ne_zero.2 Nat.card_pos.ne'), 1])
    fun σ ↦ by
      have hσ : (weilGroupExtension K).conjAct f σ =
          ⟨_, (inertiaSubgroup_normal K).conj_mem σ σ.property (weilToAbsolute K f)⟩ :=
        Subtype.ext (coe_weilGroupExtension_conjAct f σ)
      have h : (tameMonodromyCharacter K hℓ e c ((weilGroupExtension K).conjAct f σ)).toAdd =
          Nat.card 𝓀[K] * (tameMonodromyCharacter K hℓ e c σ).toAdd :=
        (congrArg (fun τ ↦ (tameMonodromyCharacter K hℓ e c τ).toAdd) hσ).trans
          (toAdd_tameMonodromyCharacter_conj hℓ e c hf σ.property)
      rw [tameUnipotentInertiaHom_apply, tameUnipotentInertiaHom_apply, h]
      refine Eq.symm ((upperRightHom_conj_of_upperTriangular (by simp)
        (tameMonodromyCharacter K hℓ e c σ).toAdd).trans ?_)
      simp

/-- The unipotent tame parameter on inertia: `ρ(σ) = [[1, c e(t_ℓ(σ))], [0, 1]]`. -/
@[simp]
theorem tameUnipotentParameter_inertiaToWeil (σ : inertiaSubgroup K) :
    tameUnipotentParameter hℓ e c hf (inertiaToWeil K σ) =
      upperRightHom (c * (e (inertiaPadicTameCharacter K hℓ σ).toAdd : ℚ_[ℓ])) := by
  rw [tameUnipotentParameter, weilGroupLift_inertiaToWeil, tameUnipotentInertiaHom_apply,
    toAdd_tameMonodromyCharacter]

/-- The unipotent tame parameter at the chosen arithmetic Frobenius lift: `ρ(f) = diag(q, 1)`. -/
@[simp]
theorem tameUnipotentParameter_apply_self :
    tameUnipotentParameter hℓ e c hf f = GeneralLinearGroup.diagonal
      ![Units.mk0 (Nat.card 𝓀[K] : ℚ_[ℓ]) (Nat.cast_ne_zero.2 Nat.card_pos.ne'), 1] :=
  weilGroupLift_apply_self hf _ _ _

/-- The matrix of the unipotent tame parameter at the chosen arithmetic Frobenius lift. -/
theorem coe_tameUnipotentParameter_apply_self :
    (tameUnipotentParameter hℓ e c hf f : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
      !![(Nat.card 𝓀[K] : ℚ_[ℓ]), 0; 0, 1] := by
  rw [tameUnipotentParameter_apply_self, coe_diagonal_apply, Matrix.diagonal_fin_two]
  simp

/-- On inertia, the unipotent tame parameter is the matrix form of the tame monodromy
representation. -/
theorem tameUnipotentParameter_inertiaToWeil_mulVec (σ : inertiaSubgroup K) (v : ℚ_[ℓ] × ℚ_[ℓ]) :
    (tameUnipotentParameter hℓ e c hf (inertiaToWeil K σ) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) *ᵥ
        ![v.1, v.2] =
      ![(tameMonodromyRepresentation K hℓ e c σ v).1,
        (tameMonodromyRepresentation K hℓ e c σ v).2] := by
  ext i
  fin_cases i
  · simp [mul_comm v.2]
  · simp

/-- Wild inertia acts trivially in the unipotent tame parameter. -/
theorem tameUnipotentParameter_eq_one_of_mem_wildInertiaSubgroup {w : WeilGroup K}
    (hw : weilToAbsolute K w ∈ wildInertiaSubgroup K) :
    tameUnipotentParameter hℓ e c hf w = 1 := by
  have hI := wildInertiaSubgroup_le_inertiaSubgroup K hw
  have hw' : inertiaToWeil K ⟨_, hI⟩ = w :=
    injective_weilToAbsolute K (weilToAbsolute_inertiaToWeil _)
  rw [← hw', tameUnipotentParameter_inertiaToWeil,
    inertiaPadicTameCharacter_eq_one_of_mem_wildInertiaSubgroup hI hw]
  simp

variable {c}

/-- **The image of inertia is infinite** in the unipotent tame parameter with `c ≠ 0`. -/
theorem infinite_range_tameUnipotentParameter_comp_inertiaToWeil (hc : c ≠ 0) :
    (Set.range fun σ ↦ tameUnipotentParameter hℓ e c hf (inertiaToWeil K σ)).Infinite := by
  -- The tame character is surjective, so the image is the set of the shears by `c * z`, `z ∈ ℤ_ℓ`.
  have hs : Function.Surjective fun σ ↦ e (inertiaPadicTameCharacter K hℓ σ).toAdd :=
    e.surjective.comp
      (Multiplicative.toAdd.surjective.comp (inertiaPadicTameCharacter_surjective K hℓ))
  have hinj : Function.Injective fun z : ℤ_[ℓ] ↦ upperRightHom (c * (z : ℚ_[ℓ])) :=
    injective_upperRightHom.comp
      ((mul_right_injective₀ hc).comp fun _ _ ↦ PadicInt.ext)
  have := CharZero.infinite ℤ_[ℓ]
  have h := Set.infinite_range_of_injective hinj
  rw [← hs.range_comp] at h
  simpa only [tameUnipotentParameter_inertiaToWeil, Function.comp_def] using h

/-- **The unipotent tame parameter has no open kernel on inertia**, for `c ≠ 0`. -/
theorem not_isOpen_ker_tameUnipotentParameter_comp_inertiaToWeil (hc : c ≠ 0) :
    ¬ IsOpen (((tameUnipotentParameter hℓ e c hf).toMonoidHom.comp (inertiaToWeil K)).ker :
      Set (inertiaSubgroup K)) := fun hopen ↦ by
  -- Otherwise the compact group `I_K` has a finite image.
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  exact infinite_range_tameUnipotentParameter_comp_inertiaToWeil hℓ e hf hc
    (by simpa [Function.comp_def] using MonoidHom.finite_range_of_isOpen_ker _ hopen)

/-- **The unipotent tame parameter is not continuous for the discrete topology** of `GL₂(ℚ_ℓ)`, for
`c ≠ 0`. -/
theorem not_continuous_discrete_rng_tameUnipotentParameter (hc : c ≠ 0) :
    ¬ Continuous[inferInstance, ⊥] (tameUnipotentParameter hℓ e c hf) := fun h ↦ by
  refine not_isOpen_ker_tameUnipotentParameter_comp_inertiaToWeil hℓ e hf hc ?_
  let _ : TopologicalSpace (GL (Fin 2) ℚ_[ℓ]) := ⊥
  have : DiscreteTopology (GL (Fin 2) ℚ_[ℓ]) := ⟨rfl⟩
  exact (isOpen_discrete ({1} : Set (GL (Fin 2) ℚ_[ℓ]))).preimage
    (h.comp (isOpenEmbedding_inertiaToWeil K).continuous)

end TauCeti.ClassFieldTheory
