/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Basic.Real.Basic

/-!
# Densities twisted by a character of the determinant

Let `χ : ℝ →*₀ ℝ` be a multiplicative character. A `CharDensity χ V m` is a real-valued function on
`m`-tuples of vectors of `V` transforming by `χ (det T)` under an ambient linear endomorphism `T`.
In geometric applications `m` is the dimension of `V`. The character `|·|` gives the densities
`TauCeti.Density` and the character `√|·|` the half-densities `TauCeti.HalfDensity`. For a fixed
`χ` these functions form a real vector space under pointwise operations.

Evaluation on a basis is a linear equivalence with ℝ. Its inverse sends a scalar `c`
to `v ↦ χ (b.det v) * c`. The evaluation and change-of-basis formulas include dimension
zero. In particular, a twisted density of degree `m` on a space with a basis of `m` vectors vanishes
on linearly dependent `m`-tuples, and it is determined by its value on any one basis.

Twisted densities are transported along linear equivalences by `LinearEquiv.mapCharDensity`, the
analogue of `Orientation.map`; along an automorphism `f` the transport is scaling by `χ (det f)⁻¹`
(`LinearEquiv.mapCharDensity_eq_smul`). One of degree `m` is read in an equal degree `m'` by
Mathlib's `LinearEquiv.cast` (`TauCeti.CharDensity.cast_apply`).

The construction adapts Li Xuanji’s implementation of densities in Tau Ceti PR #22145.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16,
  Densities.
-/

public section

namespace TauCeti

/-- A density twisted by the character `χ`: a function on `m`-tuples with the transformation law
of the character `χ` of the determinant. The top-dimensional case has `m = Module.finrank ℝ V`. -/
structure CharDensity (χ : ℝ →*₀ ℝ) (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) where
  /-- Evaluation on a tuple of vectors. -/
  toFun : (Fin m → V) → ℝ
  /-- Transformation under an ambient linear endomorphism. -/
  map_comp : ∀ (T : V →ₗ[ℝ] V) (v : Fin m → V),
    toFun (T ∘ v) = χ (LinearMap.det T) * toFun v

namespace CharDensity

variable {χ : ℝ →*₀ ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

instance : FunLike (CharDensity χ V m) (Fin m → V) ℝ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
theorem ext {μ ν : CharDensity χ V m} (h : ∀ v, μ v = ν v) : μ = ν :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : (Fin m → V) → ℝ) (h) : ((⟨f, h⟩ : CharDensity χ V m) : _ → ℝ) = f := rfl

/-- The transformation law in function-coercion notation. -/
theorem comp_apply (μ : CharDensity χ V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = χ (LinearMap.det T) * μ v := μ.map_comp T v

instance : Zero (CharDensity χ V m) := ⟨⟨0, by simp⟩⟩

instance : Add (CharDensity χ V m) := ⟨fun μ ν ↦
  ⟨μ + ν, fun T v ↦ by simp only [Pi.add_apply, comp_apply]; ring⟩⟩

instance : Neg (CharDensity χ V m) := ⟨fun μ ↦
  ⟨-μ, fun T v ↦ by simp [comp_apply]⟩⟩

instance : Sub (CharDensity χ V m) := ⟨fun μ ν ↦
  ⟨μ - ν, fun T v ↦ by simp only [Pi.sub_apply, comp_apply]; ring⟩⟩

instance {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ] : SMul R (CharDensity χ V m) :=
  ⟨fun c μ ↦ ⟨c • μ, fun T v ↦ by simp [comp_apply, mul_smul_comm]⟩⟩

@[simp]
theorem zero_apply (v : Fin m → V) : (0 : CharDensity χ V m) v = 0 := rfl

@[simp]
theorem add_apply (μ ν : CharDensity χ V m) (v : Fin m → V) : (μ + ν) v = μ v + ν v := rfl

@[simp]
theorem neg_apply (μ : CharDensity χ V m) (v : Fin m → V) : (-μ) v = -μ v := rfl

@[simp]
theorem sub_apply (μ ν : CharDensity χ V m) (v : Fin m → V) : (μ - ν) v = μ v - ν v := rfl

@[simp]
theorem smul_apply {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ]
    (c : R) (μ : CharDensity χ V m) (v : Fin m → V) : (c • μ) v = c • μ v := rfl

instance : AddCommGroup (CharDensity χ V m) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (CharDensity χ V m) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- A twisted density evaluated on an arbitrary tuple is its value on a basis multiplied by
the character of the determinant of that tuple. -/
theorem apply_eq_char_det_mul (μ : CharDensity χ V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = χ (b.det v) * μ b := by
  have hv : (b.constr ℝ v : V → V) ∘ b = v := by ext i; simp
  have hd : LinearMap.det (b.constr ℝ v) = b.det v := by
    simpa [hv, b.det_self] using (b.det_comp (b.constr ℝ v) b).symm
  calc
    μ v = μ ((b.constr ℝ v : V → V) ∘ b) := congrArg μ hv.symm
    _ = χ (b.det v) * μ b := by rw [comp_apply, hd]

/-- A twisted density is zero exactly when its value on a basis is zero. -/
@[simp]
theorem apply_basis_eq_zero_iff (μ : CharDensity χ V m) (b : Module.Basis (Fin m) ℝ V) :
    μ b = 0 ↔ μ = 0 :=
  ⟨fun h ↦ by
    ext v
    simp [apply_eq_char_det_mul μ b v, h], fun h ↦ by simp [h]⟩

end CharDensity

end TauCeti

namespace Module.Basis

open TauCeti

variable {χ : ℝ →*₀ ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Agreement on one basis determines a twisted density. -/
theorem charDensity_ext (b : Module.Basis (Fin m) ℝ V) {μ ν : CharDensity χ V m}
    (h : μ b = ν b) : μ = ν := by
  ext v
  simp only [CharDensity.apply_eq_char_det_mul _ b v, h]

/-- Construct a twisted density with prescribed value `c` on a basis `b`. -/
noncomputable def charDensity (b : Module.Basis (Fin m) ℝ V) (χ : ℝ →*₀ ℝ) (c : ℝ) :
    CharDensity χ V m where
  toFun v := χ (b.det v) * c
  map_comp T v := by rw [b.det_comp, map_mul, mul_assoc]

@[simp]
theorem charDensity_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) (v : Fin m → V) :
    charDensity b χ c v = χ (b.det v) * c := (rfl)

@[simp high]
theorem charDensity_apply_self (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    charDensity b χ c b = c := by
  rw [charDensity_apply, b.det_self, map_one, one_mul]

/-- A twisted density is the one constructed from its value on a basis. -/
@[simp]
theorem charDensity_apply_basis (b : Module.Basis (Fin m) ℝ V) (μ : CharDensity χ V m) :
    charDensity b χ (μ b) = μ :=
  b.charDensity_ext (charDensity_apply_self b (μ b))

/-- Evaluation on a basis identifies the real vector space of twisted densities with ℝ. -/
noncomputable def charDensityEquiv (b : Module.Basis (Fin m) ℝ V) (χ : ℝ →*₀ ℝ) :
    CharDensity χ V m ≃ₗ[ℝ] ℝ where
  toFun μ := μ b
  invFun := charDensity b χ
  left_inv := charDensity_apply_basis b
  right_inv := charDensity_apply_self b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem charDensityEquiv_apply (b : Module.Basis (Fin m) ℝ V) (μ : CharDensity χ V m) :
    charDensityEquiv b χ μ = μ b := (rfl)

@[simp]
theorem charDensityEquiv_symm_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    (charDensityEquiv b χ).symm c = charDensity b χ c := (rfl)

/-- Changing the basis used to construct a twisted density changes its scalar coefficient by
the character of the determinant. -/
theorem charDensity_eq_charDensity_mul (b b' : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    charDensity b χ c = charDensity b' χ (χ (b.det b') * c) := by
  apply b'.charDensity_ext
  rw [charDensity_apply, charDensity_apply_self]

/-- Top-dimensional twisted densities form a one-dimensional vector space, including when
`V` itself has dimension zero. -/
theorem finrank_charDensity (b : Module.Basis (Fin m) ℝ V) (χ : ℝ →*₀ ℝ) :
    Module.finrank ℝ (CharDensity χ V m) = 1 := by
  rw [(charDensityEquiv b χ).finrank_eq, Module.finrank_self]

end Module.Basis

namespace TauCeti.CharDensity

variable {χ : ℝ →*₀ ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- The fibre of twisted densities in the dimension of `V` is finite dimensional. This includes the
case of an infinite-dimensional `V`, whose `finrank` is zero. -/
instance : FiniteDimensional ℝ (CharDensity χ V (Module.finrank ℝ V)) := by
  by_cases h : FiniteDimensional ℝ V
  · exact ((Module.finBasis ℝ V).charDensityEquiv χ).symm.finiteDimensional
  · -- Functions on empty tuples are functions on a one-point space.
    rw [Module.finrank_of_not_finite h]
    exact FiniteDimensional.of_injective
      ({ toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        CharDensity χ V 0 →ₗ[ℝ] ((Fin 0 → V) → ℝ)) DFunLike.coe_injective

/-- A top-dimensional twisted density vanishes on a linearly dependent tuple. -/
theorem apply_eq_zero_of_not_linearIndependent (μ : CharDensity χ V m)
    (b : Module.Basis (Fin m) ℝ V) {v : Fin m → V} (hv : ¬LinearIndependent ℝ v) :
    μ v = 0 := by
  have hd : b.det v = 0 := b.det.map_linearDependent v hv
  simp [apply_eq_char_det_mul μ b v, hd]

/-- A twisted density of degree `m` read in an equal degree `m'` through `LinearEquiv.cast`: its
value on an `m'`-tuple `v` is its value on the `m`-tuple `v ∘ Fin.cast h`. -/
theorem cast_apply {m' : ℕ} (h : m = m') (μ : CharDensity χ V m) (v : Fin m' → V) :
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ CharDensity χ V q) h μ v = μ (v ∘ Fin.cast h) := by
  subst h
  rw [LinearEquiv.cast_apply, cast_eq, Fin.cast_refl, Function.comp_id]

end TauCeti.CharDensity

/-! ### Transport along linear equivalences -/

namespace LinearEquiv

open TauCeti

variable {χ : ℝ →*₀ ℝ} {V V' V'' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
  [Module ℝ V'] [AddCommGroup V''] [Module ℝ V''] {m : ℕ}

/-- The twisted density `v ↦ μ (e⁻¹ ∘ v)` on `V'`, the underlying function of
`LinearEquiv.mapCharDensity`. -/
private def mapCharDensityAux (e : V ≃ₗ[ℝ] V') (μ : CharDensity χ V m) : CharDensity χ V' m :=
  ⟨fun v ↦ μ (e.symm ∘ v), fun T v ↦ by
    -- `e⁻¹ ∘ T = (e⁻¹ T e) ∘ e⁻¹`, and conjugation does not change the determinant.
    have h : ⇑e.symm ∘ (⇑T ∘ v) =
        ⇑((e.symm : V' →ₗ[ℝ] V) ∘ₗ T ∘ₗ (e : V →ₗ[ℝ] V')) ∘ (⇑e.symm ∘ v) := by
      funext i
      simp
    rw [h, μ.comp_apply, ← LinearMap.det_conj T e.symm, LinearEquiv.symm_symm]⟩

/-- The transport `e_* μ` of a twisted density along a linear equivalence `e : V ≃ V'`, a twisted
density on `V'` with `(e_* μ) v = μ (e⁻¹ ∘ v)`. This is the analogue of `Orientation.map`. -/
noncomputable def mapCharDensity (e : V ≃ₗ[ℝ] V') : CharDensity χ V m ≃ₗ[ℝ] CharDensity χ V' m where
  toFun := mapCharDensityAux e
  invFun := mapCharDensityAux e.symm
  left_inv μ := by
    ext v
    simp [mapCharDensityAux, Function.comp_def]
  right_inv μ := by
    ext v
    simp [mapCharDensityAux, Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem mapCharDensity_apply (e : V ≃ₗ[ℝ] V') (μ : CharDensity χ V m) (v : Fin m → V') :
    e.mapCharDensity μ v = μ (e.symm ∘ v) :=
  (rfl)

@[simp]
theorem mapCharDensity_symm (e : V ≃ₗ[ℝ] V') :
    e.mapCharDensity.symm = (e.symm.mapCharDensity : CharDensity χ V' m ≃ₗ[ℝ] _) :=
  (rfl)

/-- Transport along `e` and then along `e⁻¹` is the identity. -/
@[simp]
theorem mapCharDensity_symm_mapCharDensity (e : V ≃ₗ[ℝ] V') (μ : CharDensity χ V m) :
    e.symm.mapCharDensity (e.mapCharDensity μ) = μ :=
  e.mapCharDensity.symm_apply_apply μ

/-- Transport along `e⁻¹` and then along `e` is the identity. -/
@[simp]
theorem mapCharDensity_mapCharDensity_symm (e : V ≃ₗ[ℝ] V') (μ : CharDensity χ V' m) :
    e.mapCharDensity (e.symm.mapCharDensity μ) = μ :=
  e.mapCharDensity.apply_symm_apply μ

@[simp]
theorem mapCharDensity_refl :
    (refl ℝ V).mapCharDensity = refl ℝ (CharDensity χ V m) :=
  (rfl)

theorem mapCharDensity_trans (e : V ≃ₗ[ℝ] V') (e' : V' ≃ₗ[ℝ] V'') :
    (e.trans e').mapCharDensity =
      (e.mapCharDensity.trans e'.mapCharDensity : CharDensity χ V m ≃ₗ[ℝ] _) :=
  (rfl)

/-- Transport along a linear equivalence evaluates a twisted density on the transported basis. -/
@[simp high]
theorem mapCharDensity_apply_basis_map (e : V ≃ₗ[ℝ] V') (μ : CharDensity χ V m)
    (b : Module.Basis (Fin m) ℝ V) : e.mapCharDensity μ (b.map e) = μ b := by
  rw [mapCharDensity_apply]
  congr 1
  funext i
  simp

/-- Transport along an automorphism `f` of `V` scales a twisted density by `χ (det f)⁻¹`; compare
`Orientation.map_eq_det_inv_smul`. -/
theorem mapCharDensity_eq_smul (f : V ≃ₗ[ℝ] V) (μ : CharDensity χ V m) :
    f.mapCharDensity μ = (χ (LinearMap.det (f : V →ₗ[ℝ] V)))⁻¹ • μ := by
  ext v
  rw [mapCharDensity_apply, CharDensity.smul_apply, smul_eq_mul, ← LinearEquiv.coe_toLinearMap,
    μ.comp_apply, LinearEquiv.det_coe_symm, map_inv₀]

end LinearEquiv
