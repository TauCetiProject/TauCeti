/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.BaseChange.Along
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.Eigenspace.BaseChange

/-!
# Unitary central characters at a complex embedding

Let `ρ` be a representation of `GL m F` over a field `E` and let `ι : E →+* ℂ` be an embedding. This
file defines the condition that the scalar matrices act through a character `ω` with
`|ι (ω z)| = 1` for all `z`. For `E = ℂ` and `ι = RingHom.id ℂ` it says that `ρ` has a unitary
central character. Extending the field `E` along `φ` replaces the embedding `ι` by `ι ∘ φ`.

## Main definitions

* `Representation.HasIotaUnitaryCentralCharacter ι ρ`: scalar matrices act through a character with
  values of absolute value `1` at `ι`.

## Main results

* `Representation.Equiv.hasIotaUnitaryCentralCharacter_iff`: invariance under equivalences.
* `Representation.hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff`: the condition for a
  character of `GL m F`.
* `Representation.hasIotaUnitaryCentralCharacter_baseChangeAlong_iff`: the condition after an
  extension of scalars. In particular the central character of `ℂ ⊗[E, ι] ρ` is unitary exactly when
  that of `ρ` is `ι`-unitary.
-/

public section

open Matrix TauCeti
open scoped TensorProduct

namespace Representation

variable {E F V W m : Type*} [Field E] [CommRing F] [Fintype m] [DecidableEq m]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] (ι : E →+* ℂ)
  (ρ : Representation E (GL m F) V)

/-- A representation of `GL m F` over a field `E` has an **`ι`-unitary central character** for a
field embedding `ι : E →+* ℂ` if the scalar matrices act through a character `ω` with
`|ι (ω z)| = 1` for all `z`. For a complex representation and `ι = RingHom.id ℂ` this says that the
central character is unitary. -/
def HasIotaUnitaryCentralCharacter : Prop :=
  ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
    ∀ z, ‖ι (ω z)‖ = 1

/-- Unfolding of `Representation.HasIotaUnitaryCentralCharacter`. -/
theorem hasIotaUnitaryCentralCharacter_iff : HasIotaUnitaryCentralCharacter ι ρ ↔
    ∃ ω : Fˣ →* Eˣ, (∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : E) • v) ∧
      ∀ z, ‖ι (ω z)‖ = 1 :=
  .rfl

variable {ι ρ}

/-- Equivalent representations have `ι`-unitary central characters together. -/
theorem Equiv.hasIotaUnitaryCentralCharacter_iff {σ : Representation E (GL m F) W}
    (e : ρ.Equiv σ) :
    HasIotaUnitaryCentralCharacter ι ρ ↔ HasIotaUnitaryCentralCharacter ι σ := by
  refine exists_congr fun ω ↦ and_congr_left' (forall_congr' fun z ↦ ?_)
  refine (e.toLinearEquiv.surjective.forall.trans (forall_congr' fun v ↦ ?_)).symm
  have h : e.toLinearEquiv (ρ (GeneralLinearGroup.scalar m z) v) =
      σ (GeneralLinearGroup.scalar m z) (e.toLinearEquiv v) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ v
  rw [← map_smul, ← h, e.toLinearEquiv.injective.eq_iff]

/-- The line of a character `χ` of `GL m F` has an `ι`-unitary central character exactly when `χ`
has absolute value `1` at `ι` on the scalar matrices. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff {χ : GL m F →* Eˣ} :
    HasIotaUnitaryCentralCharacter ι (ofLinearCharacter χ) ↔
      ∀ z, ‖ι (χ (GeneralLinearGroup.scalar m z))‖ = 1 :=
  ⟨fun ⟨ω, hω, hω1⟩ z ↦ by simpa [hω1] using congrArg (fun x : E ↦ ‖ι x‖) (hω z 1),
    fun h ↦ ⟨χ.comp (GeneralLinearGroup.scalar m), by simp, h⟩⟩

/-- **The central character after an extension of scalars.** The central character after an
extension along `φ : E →+* E'` is unitary at `ι` exactly when the original one is unitary at
`ι ∘ φ`. In particular the central character of `ℂ ⊗[E, ι] ρ` is unitary exactly when that of `ρ`
is `ι`-unitary. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_baseChangeAlong_iff {E' : Type*} [Field E'] {φ : E →+* E'}
    {ι : E' →+* ℂ} :
    HasIotaUnitaryCentralCharacter ι (ρ.baseChangeAlong φ) ↔
      HasIotaUnitaryCentralCharacter (ι.comp φ) ρ := by
  -- The structure homomorphism of the `E`-algebra `E'` is `φ` by definition.
  let := φ.toAlgebra
  have hφ : algebraMap E E' = φ := RingHom.algebraMap_toAlgebra φ
  refine (ρ.baseChangeEquivBaseChangeAlongAlgebraMap
    (B := E')).hasIotaUnitaryCentralCharacter_iff.symm.trans ?_
  rw [hasIotaUnitaryCentralCharacter_iff, hasIotaUnitaryCentralCharacter_iff]
  constructor
  · rintro ⟨ω, hω, hω1⟩
    cases subsingleton_or_nontrivial V with
    | inl _ => exact ⟨1, fun _ _ ↦ Subsingleton.elim _ _, by simp⟩
    | inr _ =>
      have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := E) (B := E') V
      -- For `v₀ ≠ 0` the vector `1 ⊗ v₀` has the eigenvalue `ω z`, which therefore lies in `E`.
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      obtain ⟨ω₀, rfl, -⟩ := (ω.existsUnique_comp_eq_iff_of_injective
          (Units.map (algebraMap E E' : E →* E'))
          (Units.map_injective (algebraMap E E').injective)).2 fun z ↦ by
        have hz : Module.End.HasEigenvector ((ρ (GeneralLinearGroup.scalar m z)).baseChange E')
            (ω z : E') (1 ⊗ₜ v₀) :=
          Module.End.hasEigenvector_iff.2
            ⟨Module.End.mem_eigenspace_iff.2 (by rw [← baseChange_apply, hω]),
              (map_ne_zero_iff (TensorProduct.mk E E' V 1) hinj).2 hv₀⟩
        obtain ⟨c, hc, -⟩ := Module.End.hasEigenvector_baseChange_one_tmul_iff.1 hz
        exact (mem_range_iff_exists_units_map_eq (algebraMap E E') (ω z)).1 ⟨c, hc⟩
      refine ⟨ω₀, fun z v ↦ hinj ?_, by simpa [hφ] using hω1⟩
      simpa only [baseChange_apply, LinearMap.baseChange_tmul, MonoidHom.comp_apply, Units.coe_map,
        MonoidHom.coe_ofClass, algebraMap_smul, ← TensorProduct.tmul_smul,
        TensorProduct.mk_apply] using hω z (1 ⊗ₜ v)
  · rintro ⟨ω, hω, hω1⟩
    refine ⟨(Units.map (φ : E →* E')).comp ω, fun z v ↦ ?_, by simpa using hω1⟩
    induction v using TensorProduct.inductionOn with
    | tmul c v =>
      rw [baseChange_apply, LinearMap.baseChange_tmul, hω, TensorProduct.tmul_smul,
        ← algebraMap_smul E' (ω z : E), hφ]
      simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]

end Representation
