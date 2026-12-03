/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Basic.Real.Basic

/-!
# Densities on real vector spaces

A `Density V m` is a real-valued function on `m`-tuples transforming by the absolute
value of the determinant of an ambient linear endomorphism. In geometric applications,
`m` is the dimension of `V`: these are signed top-dimensional densities, with no chosen
orientation. They form a real vector space under pointwise operations.

Evaluation on a basis is a linear equivalence with ℝ. Its inverse sends a scalar `c`
to `v ↦ |b.det v| * c`. The evaluation and change-of-basis formulas include dimension
zero. In particular, a density vanishes on dependent tuples in positive dimension,
and a density is determined by its value on any one basis. This is the linear fibre
used for orientation-free integration and density-valued test sections.

Densities are transported along linear equivalences by `TauCeti.Density.map`, the analogue of
`Orientation.map`; along an automorphism `f` the transport is scaling by `|det f|⁻¹`
(`TauCeti.Density.map_eq_abs_det_inv_smul`). A density of degree `m` is read in an equal degree
`m'` by `TauCeti.Density.castDegree`.

The construction adapts Li Xuanji’s implementation in Tau Ceti PR #22145.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16,
  Densities.
-/

public section

namespace TauCeti

/-- A top-dimensional density, expressed on `m`-tuples by the absolute determinant
transformation law. The top-dimensional case has `m = Module.finrank ℝ V`. Values may
be negative; positivity is not part of the carrier. -/
structure Density (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) where
  /-- Evaluation on a tuple of vectors. -/
  toFun : (Fin m → V) → ℝ
  /-- Transformation under an ambient linear endomorphism. -/
  map_comp : ∀ (T : V →ₗ[ℝ] V) (v : Fin m → V),
    toFun (T ∘ v) = |LinearMap.det T| * toFun v

namespace Density

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

instance : FunLike (Density V m) (Fin m → V) ℝ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
theorem ext {μ ν : Density V m} (h : ∀ v, μ v = ν v) : μ = ν :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : (Fin m → V) → ℝ) (h) : (mk f h : (Fin m → V) → ℝ) = f := rfl

/-- The density transformation law in function-coercion notation. -/
theorem comp_apply (μ : Density V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = |LinearMap.det T| * μ v := μ.map_comp T v

instance : Zero (Density V m) := ⟨⟨0, by simp⟩⟩

instance : Add (Density V m) := ⟨fun μ ν ↦
  ⟨μ + ν, fun T v ↦ by simp only [Pi.add_apply, comp_apply]; ring⟩⟩

instance : Neg (Density V m) := ⟨fun μ ↦
  ⟨-μ, fun T v ↦ by simp [comp_apply]⟩⟩

instance : Sub (Density V m) := ⟨fun μ ν ↦
  ⟨μ - ν, fun T v ↦ by simp only [Pi.sub_apply, comp_apply]; ring⟩⟩

instance {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ] : SMul R (Density V m) :=
  ⟨fun c μ ↦ ⟨c • μ, fun T v ↦ by simp [comp_apply, mul_smul_comm]⟩⟩

@[simp]
theorem zero_apply (v : Fin m → V) : (0 : Density V m) v = 0 := rfl

@[simp]
theorem add_apply (μ ν : Density V m) (v : Fin m → V) : (μ + ν) v = μ v + ν v := rfl

@[simp]
theorem neg_apply (μ : Density V m) (v : Fin m → V) : (-μ) v = -μ v := rfl

@[simp]
theorem sub_apply (μ ν : Density V m) (v : Fin m → V) : (μ - ν) v = μ v - ν v := rfl

@[simp]
theorem smul_apply {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ]
    (c : R) (μ : Density V m) (v : Fin m → V) : (c • μ) v = c • μ v := rfl

instance : AddCommGroup (Density V m) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (Density V m) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- A density evaluated on an arbitrary tuple is its value on a basis multiplied by
the absolute determinant of that tuple. -/
theorem apply_eq_abs_det_mul (μ : Density V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = |b.det v| * μ b := by
  have hv : (b.constr ℝ v : V → V) ∘ b = v := by ext i; simp
  have hd : LinearMap.det (b.constr ℝ v) = b.det v := by
    simpa [hv, b.det_self] using (b.det_comp (b.constr ℝ v) b).symm
  calc
    μ v = μ ((b.constr ℝ v : V → V) ∘ b) := congrArg μ hv.symm
    _ = |b.det v| * μ b := by rw [comp_apply, hd]

/-- A density is zero exactly when its value on a basis is zero. -/
@[simp]
theorem apply_basis_eq_zero_iff (μ : Density V m) (b : Module.Basis (Fin m) ℝ V) :
    μ b = 0 ↔ μ = 0 :=
  ⟨fun h ↦ by
    ext v
    simp [Density.apply_eq_abs_det_mul μ b v, h], fun h ↦ by simp [h]⟩

end Density

end TauCeti

namespace Module.Basis

open TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Agreement on one basis determines a density. -/
theorem density_ext (b : Module.Basis (Fin m) ℝ V) {μ ν : Density V m}
    (h : μ b = ν b) : μ = ν := by
  ext v
  simp only [Density.apply_eq_abs_det_mul _ b v, h]

/-- Construct a density with prescribed value `c` on a basis `b`. -/
noncomputable def density (b : Module.Basis (Fin m) ℝ V) (c : ℝ) : Density V m where
  toFun v := |b.det v| * c
  map_comp T v := by simp [abs_mul, mul_assoc]

@[simp]
theorem density_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) (v : Fin m → V) :
    density b c v = |b.det v| * c := (rfl)

theorem density_apply_self (b : Module.Basis (Fin m) ℝ V) (c : ℝ) : density b c b = c := by
  simp [b.det_self]

/-- Evaluation on a basis identifies the real vector space of densities with ℝ. -/
noncomputable def densityEquiv (b : Module.Basis (Fin m) ℝ V) : Density V m ≃ₗ[ℝ] ℝ where
  toFun μ := μ b
  invFun := density b
  left_inv μ := b.density_ext (density_apply_self b (μ b))
  right_inv := density_apply_self b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem densityEquiv_apply (b : Module.Basis (Fin m) ℝ V) (μ : Density V m) :
    densityEquiv b μ = μ b := (rfl)

@[simp]
theorem densityEquiv_symm_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    (densityEquiv b).symm c = density b c := (rfl)

/-- Changing the basis used to construct a density changes its scalar coefficient by
the absolute determinant. -/
theorem density_eq_density_mul (b b' : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    density b c = density b' (|b.det b'| * c) := by
  apply b'.density_ext
  simp [b'.det_self]

/-- Top-dimensional densities form a one-dimensional vector space, including when
`V` itself has dimension zero. -/
theorem finrank_density (b : Module.Basis (Fin m) ℝ V) :
    Module.finrank ℝ (Density V m) = 1 := by
  rw [(densityEquiv b).finrank_eq, Module.finrank_self]

end Module.Basis

namespace TauCeti.Density

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- The density fibre in the dimension of `V` is finite dimensional. -/
noncomputable instance [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (Density V (Module.finrank ℝ V)) :=
  (Module.finBasis ℝ V).densityEquiv.symm.finiteDimensional

/-- A top-dimensional density vanishes on a linearly dependent tuple. -/
theorem apply_eq_zero_of_not_linearIndependent (μ : Density V m)
    (b : Module.Basis (Fin m) ℝ V) {v : Fin m → V} (hv : ¬LinearIndependent ℝ v) :
    μ v = 0 := by
  have hd : b.det v = 0 := b.det.map_linearDependent v hv
  simp [apply_eq_abs_det_mul μ b v, hd]

/-! ### Transport along linear equivalences -/

variable {V' V'' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup V''] [Module ℝ V'']

/-- The density `v ↦ μ (e⁻¹ ∘ v)` on `V'`, the underlying function of `TauCeti.Density.map`. -/
private def mapAux (e : V ≃ₗ[ℝ] V') (μ : Density V m) : Density V' m :=
  ⟨fun v ↦ μ (e.symm ∘ v), fun T v ↦ by
    -- `e⁻¹ ∘ T = (e⁻¹ T e) ∘ e⁻¹`, and conjugation does not change the determinant.
    have h : ⇑e.symm ∘ (⇑T ∘ v) =
        ⇑((e.symm : V' →ₗ[ℝ] V) ∘ₗ T ∘ₗ (e : V →ₗ[ℝ] V')) ∘ (⇑e.symm ∘ v) := by
      funext i
      simp
    rw [h, comp_apply, ← LinearMap.det_conj T e.symm, LinearEquiv.symm_symm]⟩

/-- The transport `e_* μ` of a density along a linear equivalence `e : V ≃ V'`, a density on `V'`
with `(e_* μ) v = μ (e⁻¹ ∘ v)`. This is the density analogue of `Orientation.map`. -/
noncomputable def map (e : V ≃ₗ[ℝ] V') : Density V m ≃ₗ[ℝ] Density V' m where
  toFun := mapAux e
  invFun := mapAux e.symm
  left_inv μ := by
    ext v
    simp [mapAux, Function.comp_def]
  right_inv μ := by
    ext v
    simp [mapAux, Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem map_apply (e : V ≃ₗ[ℝ] V') (μ : Density V m) (v : Fin m → V') :
    map e μ v = μ (e.symm ∘ v) :=
  (rfl)

@[simp]
theorem map_symm (e : V ≃ₗ[ℝ] V') : (map e).symm = (map e.symm : Density V' m ≃ₗ[ℝ] _) :=
  (rfl)

@[simp]
theorem map_refl : map (LinearEquiv.refl ℝ V) = LinearEquiv.refl ℝ (Density V m) :=
  (rfl)

theorem map_trans (e : V ≃ₗ[ℝ] V') (e' : V' ≃ₗ[ℝ] V'') :
    map (e.trans e') = ((map e).trans (map e') : Density V m ≃ₗ[ℝ] _) :=
  (rfl)

/-- Transport along a linear equivalence evaluates a density on the transported basis. -/
theorem map_apply_basis_map (e : V ≃ₗ[ℝ] V') (μ : Density V m) (b : Module.Basis (Fin m) ℝ V) :
    map e μ (b.map e) = μ b := by
  rw [map_apply]
  congr 1
  funext i
  simp

/-- Transport along an automorphism `f` of `V` scales a density by `|det f|⁻¹`; compare
`Orientation.map_eq_det_inv_smul`. -/
theorem map_eq_abs_det_inv_smul (f : V ≃ₗ[ℝ] V) (μ : Density V m) :
    map f μ = |LinearMap.det (f : V →ₗ[ℝ] V)|⁻¹ • μ := by
  ext v
  rw [map_apply, smul_apply, smul_eq_mul, ← LinearEquiv.coe_toLinearMap, comp_apply,
    LinearEquiv.det_coe_symm, abs_inv]

/-! ### Changes of degree -/

/-- A density of degree `m` read in degree `m'`, for `m = m'`: its value on an `m'`-tuple `v` is
its value on the `m`-tuple `v ∘ Fin.cast h`. -/
def castDegree {m' : ℕ} (h : m = m') : Density V m →ₗ[ℝ] Density V m' where
  toFun μ := ⟨fun v ↦ μ (v ∘ Fin.cast h), fun T v ↦ μ.comp_apply T (v ∘ Fin.cast h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem castDegree_apply {m' : ℕ} (h : m = m') (μ : Density V m) (v : Fin m' → V) :
    castDegree h μ v = μ (v ∘ Fin.cast h) :=
  (rfl)

/-- Reading a density in its own degree does not change it. -/
@[simp]
theorem castDegree_rfl (μ : Density V m) : castDegree rfl μ = μ := by
  ext v
  rw [castDegree_apply, Fin.cast_refl, Function.comp_id]

end TauCeti.Density
