/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SemilinearGroup.OneDimensional

/-!
# The normalizer of `Eˣ` in `GL_F(E)`

Let `E/F` be a field extension. The units of `E` act on the `F`-vector space `E` by left
multiplication, giving a subgroup `TauCeti.lmulUnitsRange F E` of the general linear group
`GL_F(E)`. Its normalizer consists of the `F`-linear automorphisms `v ↦ c τ(v)` of `E` with
`c ∈ Eˣ` and `τ` an `F`-algebra automorphism of `E` (`TauCeti.mulGalois`), and the pair `(c, τ)`
is unique, so the normalizer is in bijection with `Eˣ × Gal(E/F)`.

Forgetting `F`-linearity identifies the multiplications with `TauCeti.scalarInt E E`.
By `TauCeti.normalizer_scalarInt` the normalizer acts semilinearly, and `F`-linearity
forces the companion automorphism to fix `F`.

## Main declarations

* `TauCeti.lmulUnitsRange`: the units of `E` acting by multiplication, in `GL_F(E)`.
* `TauCeti.units_range_lmul`: these are the units of the algebra of multiplications by `E`.
* `TauCeti.mulGalois`: the automorphism `v ↦ c τ(v)`.
* `TauCeti.mem_normalizer_lmulUnitsRange_iff`: the normalizer of `Eˣ` in `GL_F(E)` consists of
  the maps `v ↦ c τ(v)`.
* `TauCeti.normalizerLmulUnitsRangeEquiv`: the bijection with `Eˣ × Gal(E/F)`.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]

variable (F E) in
/-- The units of `E` acting on `E` by left multiplication, as a subgroup of `GL_F(E)`. -/
noncomputable def lmulUnitsRange : Subgroup (LinearMap.GeneralLinearGroup F E) :=
  (Units.map (Algebra.lmul F E : E →* Module.End F E)).range

/-- The members of `TauCeti.lmulUnitsRange F E` are the multiplications by units of `E`. -/
theorem mem_lmulUnitsRange_iff {u : LinearMap.GeneralLinearGroup F E} :
    u ∈ lmulUnitsRange F E ↔ ∃ x : Eˣ, Units.map (Algebra.lmul F E : E →* Module.End F E) x = u :=
  Iff.rfl

/-- Multiplication by a unit of `E` lies in `TauCeti.lmulUnitsRange F E`. -/
@[simp]
theorem units_map_lmul_mem_lmulUnitsRange (x : Eˣ) :
    Units.map (Algebra.lmul F E : E →* Module.End F E) x ∈ lmulUnitsRange F E :=
  ⟨x, rfl⟩

variable (F E) in
/-- The units of the algebra of multiplications by the elements of a field `E` are the
multiplications by the units of `E`. -/
theorem units_range_lmul :
    (Algebra.lmul F E).range.toSubmonoid.units = lmulUnitsRange F E := by
  ext w
  rw [Submonoid.mem_units_iff, mem_lmulUnitsRange_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    have hyz : y * z = 1 := Algebra.lmul_injective (R := F) (by
      rw [map_mul, map_one]
      exact (congrArg₂ (· * ·) hy hz).trans w.mul_inv)
    exact ⟨Units.mkOfMulEqOne y z hyz, Units.ext hy⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨↑x⁻¹, rfl⟩⟩

/-- The automorphism `v ↦ c τ(v)` of `E` as an element of `GL_F(E)`, for `c ∈ Eˣ` and
`τ ∈ Gal(E/F)`. -/
noncomputable def mulGalois (c : Eˣ) (τ : E ≃ₐ[F] E) : LinearMap.GeneralLinearGroup F E :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (τ.toLinearEquiv.trans (c.mulLeftLinearEquiv F E))

/-- The value of `v ↦ c τ(v)` at `v`. -/
@[simp]
theorem mulGalois_apply (c : Eˣ) (τ : E ≃ₐ[F] E) (v : E) :
    (mulGalois c τ : E →ₗ[F] E) v = c * τ v :=
  (rfl)

/-- `v ↦ c τ(v)` conjugates multiplication by `x` to multiplication by `τ x`. -/
theorem mulGalois_mul_lmul (c : Eˣ) (τ : E ≃ₐ[F] E) (x : E) :
    (mulGalois c τ : E →ₗ[F] E) * Algebra.lmul F E x =
      Algebra.lmul F E (τ x) * (mulGalois c τ : E →ₗ[F] E) := by
  ext v
  simp only [mul_apply_eq_comp, mulGalois_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', map_mul]
  ring

/-- The inverse of `v ↦ c τ(v)` is `w ↦ τ⁻¹(c⁻¹) τ⁻¹(w)`. -/
@[simp]
theorem mulGalois_inv (c : Eˣ) (τ : E ≃ₐ[F] E) :
    (mulGalois c τ)⁻¹ = mulGalois (Units.map (τ.symm : E →* E) c⁻¹) τ.symm := by
  refine inv_eq_of_mul_eq_one_right (Units.ext (LinearMap.ext fun v ↦ ?_))
  simp

/-- `v ↦ c τ(v)` multiplies as in `Eˣ ⋊ Gal(E/F)`: `(c, τ) (c', τ') = (c τ(c'), τ τ')`. -/
@[simp]
theorem mulGalois_mul (c c' : Eˣ) (τ τ' : E ≃ₐ[F] E) :
    mulGalois c τ * mulGalois c' τ' = mulGalois (c * Units.map (τ : E →* E) c') (τ * τ') :=
  Units.ext (LinearMap.ext fun v ↦ by simp [mul_assoc])

/-- `v ↦ c id(v)` is multiplication by `c`. -/
@[simp]
theorem mulGalois_one_right (c : Eˣ) :
    mulGalois c (1 : E ≃ₐ[F] E) = Units.map (Algebra.lmul F E : E →* Module.End F E) c :=
  Units.ext (LinearMap.ext fun v ↦ by simp [Algebra.coe_lmul_eq_mul])

/-- Conjugation by `v ↦ c τ(v)` maps the units of `E` acting by multiplication into themselves. -/
theorem mulGalois_conj_mem_lmulUnitsRange (c : Eˣ) (τ : E ≃ₐ[F] E)
    {u : LinearMap.GeneralLinearGroup F E} (hu : u ∈ lmulUnitsRange F E) :
    mulGalois c τ * u * (mulGalois c τ)⁻¹ ∈ lmulUnitsRange F E := by
  obtain ⟨x, rfl⟩ := mem_lmulUnitsRange_iff.1 hu
  refine mem_lmulUnitsRange_iff.2 ⟨Units.map (τ : E →* E) x, Units.ext ?_⟩
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
  rw [mulGalois_mul_lmul, mul_assoc, Units.mul_inv, mul_one]

/-- **The normalizer of `Eˣ` in `GL_F(E)`** consists of the maps `v ↦ c τ(v)` with `c ∈ Eˣ` and
`τ ∈ Gal(E/F)`. -/
theorem mem_normalizer_lmulUnitsRange_iff {φ : LinearMap.GeneralLinearGroup F E} :
    φ ∈ Subgroup.normalizer (lmulUnitsRange F E : Set (LinearMap.GeneralLinearGroup F E)) ↔
      ∃ c : Eˣ, ∃ τ : E ≃ₐ[F] E, φ = mulGalois c τ := by
  constructor
  · intro hφ
    let ρ := (linearToInt F E).comp
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F E).toMonoidHom
    have hmap : (lmulUnitsRange F E).map ρ = scalarInt E E := by
      rw [lmulUnitsRange, MonoidHom.map_range, ← range_toModuleAut_eq_scalarInt]
      congr 1
      ext u v
      simp [ρ, Algebra.coe_lmul_eq_mul, Units.smul_def]
    have h := Subgroup.le_normalizer_map (H := lmulUnitsRange F E) ρ
      (Subgroup.mem_map_of_mem ρ hφ)
    rw [hmap, normalizer_scalarInt, mem_semilinearGroup_self_iff] at h
    obtain ⟨c, σ, hσ⟩ := h
    simp only [ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, linearToInt_apply,
      LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv] at hσ
    have hsmul (r : F) (v : E) : σ (r • v) = r • σ v := by
      apply mul_left_cancel₀ c.ne_zero
      simpa only [hσ, mul_smul_comm] using (φ : E →ₗ[F] E).map_smul r v
    exact ⟨c, { σ with map_smul' := hsmul }, Units.ext (LinearMap.ext hσ)⟩
  · rintro ⟨c, τ, rfl⟩
    refine Subgroup.mem_normalizer_iff.2 fun u ↦ ?_
    refine ⟨mulGalois_conj_mem_lmulUnitsRange c τ, fun hu ↦ ?_⟩
    have h := mulGalois_conj_mem_lmulUnitsRange (Units.map (τ.symm : E →* E) c⁻¹) τ.symm hu
    rw [← mulGalois_inv, inv_inv] at h
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h

/-- The factorization `v ↦ c τ(v)` is unique. -/
theorem mulGalois_injective :
    Function.Injective fun p : Eˣ × (E ≃ₐ[F] E) ↦ mulGalois p.1 p.2 := by
  rintro ⟨c, τ⟩ ⟨c', τ'⟩ h
  have h' (v : E) := congrArg (fun u : LinearMap.GeneralLinearGroup F E ↦ (u : E →ₗ[F] E) v) h
  simp only [mulGalois_apply] at h'
  have hc : c = c' := Units.ext (by simpa using h' 1)
  subst hc
  exact Prod.ext rfl (AlgEquiv.ext fun v ↦ mul_left_cancel₀ c.ne_zero (h' v))

/-- `v ↦ c τ(v)` determines `c` and `τ`. -/
@[simp]
theorem mulGalois_inj {c c' : Eˣ} {τ τ' : E ≃ₐ[F] E} :
    mulGalois c τ = mulGalois c' τ' ↔ c = c' ∧ τ = τ' := by
  refine ⟨fun h ↦ Prod.ext_iff.1 (mulGalois_injective (a₁ := (c, τ)) (a₂ := (c', τ')) h), ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

/-- `v ↦ c τ(v)` is a multiplication by a unit of `E` exactly when `τ` is the identity. -/
@[simp]
theorem mulGalois_mem_lmulUnitsRange_iff {c : Eˣ} {τ : E ≃ₐ[F] E} :
    mulGalois c τ ∈ lmulUnitsRange F E ↔ τ = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  obtain ⟨x, hx⟩ := mem_lmulUnitsRange_iff.1 h
  rw [← mulGalois_one_right] at hx
  exact (mulGalois_inj.1 hx).2.symm

/-- **The normalizer of `Eˣ` in `GL_F(E)` is in bijection with `Eˣ × Gal(E/F)`**, by
`(c, τ) ↦ (v ↦ c τ(v))`. -/
noncomputable def normalizerLmulUnitsRangeEquiv :
    Eˣ × (E ≃ₐ[F] E) ≃
      Subgroup.normalizer (lmulUnitsRange F E : Set (LinearMap.GeneralLinearGroup F E)) :=
  Equiv.ofBijective
    (fun p ↦ ⟨mulGalois p.1 p.2, mem_normalizer_lmulUnitsRange_iff.2 ⟨p.1, p.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ mulGalois_injective (congrArg Subtype.val h), fun ⟨_, hφ⟩ ↦ by
      obtain ⟨c, τ, rfl⟩ := mem_normalizer_lmulUnitsRange_iff.1 hφ
      exact ⟨(c, τ), rfl⟩⟩

/-- The bijection sends `(c, τ)` to `v ↦ c τ(v)`. -/
@[simp]
theorem coe_normalizerLmulUnitsRangeEquiv_apply (p : Eˣ × (E ≃ₐ[F] E)) :
    (normalizerLmulUnitsRangeEquiv p : LinearMap.GeneralLinearGroup F E) = mulGalois p.1 p.2 :=
  (rfl)

end TauCeti
