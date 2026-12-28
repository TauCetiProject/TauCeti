/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Density.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Half-densities on real vector spaces

A `HalfDensity V m` is a real-valued function on `m`-tuples of vectors of `V` transforming by the
positive square root `√|det T|` of the absolute determinant of an ambient linear endomorphism `T`.
As for `TauCeti.Density`, geometric applications take `m` to be the dimension of `V`, values may be
negative, and no orientation is chosen. Half-densities form a real vector space, on which
evaluation on a basis is a linear equivalence with `ℝ`.

The space of half-densities is the positive square root of the space of densities:

* the product of two half-densities is a density, bilinearly (`TauCeti.HalfDensity.mul`), and the
  square of a half-density is nonnegative;
* a nonnegative density `ρ` is the square of the half-density `v ↦ √(ρ v)`
  (`TauCeti.Density.sqrt`, `TauCeti.Density.mul_sqrt_self`);
* half-densities with equal squares agree up to sign
  (`TauCeti.HalfDensity.mul_self_eq_mul_self_iff`).

Half-densities are transported along linear equivalences by `TauCeti.HalfDensity.map`, compatibly
with products. Along an automorphism `f` the transport is scaling by `(√|det f|)⁻¹`
(`TauCeti.HalfDensity.map_eq_sqrt_abs_det_inv_smul`), so the dilation by `2` of a line scales a
half-density by `(√2)⁻¹` and its square by `2⁻¹`.

## References

* W. Graham, D. A. Vogan, Jr.,
  [*Geometric quantization for nilpotent coadjoint orbits*](https://math.mit.edu/~dav/quant.pdf),
  Definition 5.5.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
-/

public section

namespace TauCeti

/-- A top-dimensional half-density, expressed on `m`-tuples by the transformation law with the
square root of the absolute determinant. The top-dimensional case has `m = Module.finrank ℝ V`.
Values may be negative; positivity is not part of the carrier. -/
structure HalfDensity (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) where
  /-- Evaluation on a tuple of vectors. -/
  toFun : (Fin m → V) → ℝ
  /-- Transformation under an ambient linear endomorphism. -/
  map_comp : ∀ (T : V →ₗ[ℝ] V) (v : Fin m → V),
    toFun (T ∘ v) = √|LinearMap.det T| * toFun v

namespace HalfDensity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

instance : FunLike (HalfDensity V m) (Fin m → V) ℝ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
theorem ext {μ ν : HalfDensity V m} (h : ∀ v, μ v = ν v) : μ = ν :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : (Fin m → V) → ℝ) (h) : (mk f h : (Fin m → V) → ℝ) = f := rfl

/-- The half-density transformation law in function-coercion notation. -/
theorem comp_apply (μ : HalfDensity V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = √|LinearMap.det T| * μ v := μ.map_comp T v

instance : Zero (HalfDensity V m) := ⟨⟨0, by simp⟩⟩

instance : Add (HalfDensity V m) := ⟨fun μ ν ↦
  ⟨μ + ν, fun T v ↦ by simp only [Pi.add_apply, comp_apply]; ring⟩⟩

instance : Neg (HalfDensity V m) := ⟨fun μ ↦
  ⟨-μ, fun T v ↦ by simp [comp_apply]⟩⟩

instance : Sub (HalfDensity V m) := ⟨fun μ ν ↦
  ⟨μ - ν, fun T v ↦ by simp only [Pi.sub_apply, comp_apply]; ring⟩⟩

instance {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ] : SMul R (HalfDensity V m) :=
  ⟨fun c μ ↦ ⟨c • μ, fun T v ↦ by simp [comp_apply, mul_smul_comm]⟩⟩

@[simp]
theorem zero_apply (v : Fin m → V) : (0 : HalfDensity V m) v = 0 := rfl

@[simp]
theorem add_apply (μ ν : HalfDensity V m) (v : Fin m → V) : (μ + ν) v = μ v + ν v := rfl

@[simp]
theorem neg_apply (μ : HalfDensity V m) (v : Fin m → V) : (-μ) v = -μ v := rfl

@[simp]
theorem sub_apply (μ ν : HalfDensity V m) (v : Fin m → V) : (μ - ν) v = μ v - ν v := rfl

@[simp]
theorem smul_apply {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ]
    (c : R) (μ : HalfDensity V m) (v : Fin m → V) : (c • μ) v = c • μ v := rfl

instance : AddCommGroup (HalfDensity V m) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (HalfDensity V m) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- A half-density evaluated on an arbitrary tuple is its value on a basis multiplied by the
square root of the absolute determinant of that tuple. -/
theorem apply_eq_sqrt_abs_det_mul (μ : HalfDensity V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = √|b.det v| * μ b := by
  have hv : (b.constr ℝ v : V → V) ∘ b = v := by ext i; simp
  have hd : LinearMap.det (b.constr ℝ v) = b.det v := by
    simpa [hv, b.det_self] using (b.det_comp (b.constr ℝ v) b).symm
  calc
    μ v = μ ((b.constr ℝ v : V → V) ∘ b) := congrArg μ hv.symm
    _ = √|b.det v| * μ b := by rw [comp_apply, hd]

/-- A half-density is zero exactly when its value on a basis is zero. -/
@[simp]
theorem apply_basis_eq_zero_iff (μ : HalfDensity V m) (b : Module.Basis (Fin m) ℝ V) :
    μ b = 0 ↔ μ = 0 :=
  ⟨fun h ↦ by
    ext v
    rw [μ.apply_eq_sqrt_abs_det_mul b v, h, mul_zero, zero_apply], fun h ↦ by rw [h, zero_apply]⟩

end HalfDensity

end TauCeti

namespace Module.Basis

open TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Agreement on one basis determines a half-density. -/
theorem halfDensity_ext (b : Module.Basis (Fin m) ℝ V) {μ ν : HalfDensity V m}
    (h : μ b = ν b) : μ = ν := by
  ext v
  rw [μ.apply_eq_sqrt_abs_det_mul b v, ν.apply_eq_sqrt_abs_det_mul b v, h]

/-- Construct a half-density with prescribed value `c` on a basis `b`. -/
noncomputable def halfDensity (b : Module.Basis (Fin m) ℝ V) (c : ℝ) : HalfDensity V m where
  toFun v := √|b.det v| * c
  map_comp T v := by
    simp only [Module.Basis.det_comp, abs_mul, Real.sqrt_mul (abs_nonneg _), mul_assoc]

@[simp]
theorem halfDensity_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) (v : Fin m → V) :
    halfDensity b c v = √|b.det v| * c := (rfl)

theorem halfDensity_apply_self (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    halfDensity b c b = c := by
  rw [halfDensity_apply, b.det_self, abs_one, Real.sqrt_one, one_mul]

/-- Evaluation on a basis identifies the real vector space of half-densities with `ℝ`. -/
noncomputable def halfDensityEquiv (b : Module.Basis (Fin m) ℝ V) : HalfDensity V m ≃ₗ[ℝ] ℝ where
  toFun μ := μ b
  invFun := halfDensity b
  left_inv μ := b.halfDensity_ext (halfDensity_apply_self b (μ b))
  right_inv := halfDensity_apply_self b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem halfDensityEquiv_apply (b : Module.Basis (Fin m) ℝ V) (μ : HalfDensity V m) :
    halfDensityEquiv b μ = μ b := (rfl)

@[simp]
theorem halfDensityEquiv_symm_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    (halfDensityEquiv b).symm c = halfDensity b c := (rfl)

/-- Changing the basis used to construct a half-density changes its scalar coefficient by the
square root of the absolute determinant. -/
theorem halfDensity_eq_halfDensity_mul (b b' : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    halfDensity b c = halfDensity b' (√|b.det b'| * c) := by
  apply b'.halfDensity_ext
  rw [halfDensity_apply, halfDensity_apply_self]

/-- Top-dimensional half-densities form a one-dimensional vector space, including when `V` itself
has dimension zero. -/
theorem finrank_halfDensity (b : Module.Basis (Fin m) ℝ V) :
    Module.finrank ℝ (HalfDensity V m) = 1 := by
  rw [(halfDensityEquiv b).finrank_eq, Module.finrank_self]

end Module.Basis

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

namespace HalfDensity

/-- The half-density fibre in the dimension of `V` is finite dimensional. This includes the case of
an infinite-dimensional `V`, whose `finrank` is zero. -/
instance : FiniteDimensional ℝ (HalfDensity V (Module.finrank ℝ V)) := by
  by_cases h : FiniteDimensional ℝ V
  · exact (Module.finBasis ℝ V).halfDensityEquiv.symm.finiteDimensional
  · -- Half-densities on empty tuples are functions on a one-point space.
    rw [Module.finrank_of_not_finite h]
    exact FiniteDimensional.of_injective
      ({ toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        HalfDensity V 0 →ₗ[ℝ] ((Fin 0 → V) → ℝ)) DFunLike.coe_injective

/-! ### Products of half-densities -/

/-- The pointwise product of two half-densities, the underlying function of
`TauCeti.HalfDensity.mul`. -/
private noncomputable def mulAux (μ ν : HalfDensity V m) : Density V m where
  toFun v := μ v * ν v
  map_comp T v := by
    simp only [comp_apply]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (abs_nonneg _)]

private theorem mulAux_apply (μ ν : HalfDensity V m) (v : Fin m → V) :
    mulAux μ ν v = μ v * ν v := rfl

/-- **The product of two half-densities is a density.** The product `v ↦ μ v * ν v`, as a bilinear
map. -/
noncomputable def mul : HalfDensity V m →ₗ[ℝ] HalfDensity V m →ₗ[ℝ] Density V m :=
  LinearMap.mk₂ ℝ mulAux
    (fun μ₁ μ₂ ν ↦ Density.ext fun v ↦ by
      rw [Density.add_apply, mulAux_apply, mulAux_apply, mulAux_apply, add_apply, add_mul])
    (fun c μ ν ↦ Density.ext fun v ↦ by
      rw [Density.smul_apply, mulAux_apply, mulAux_apply, smul_apply, smul_mul_assoc])
    (fun μ ν₁ ν₂ ↦ Density.ext fun v ↦ by
      rw [Density.add_apply, mulAux_apply, mulAux_apply, mulAux_apply, add_apply, mul_add])
    (fun c μ ν ↦ Density.ext fun v ↦ by
      rw [Density.smul_apply, mulAux_apply, mulAux_apply, smul_apply, mul_smul_comm])

@[simp]
theorem mul_apply (μ ν : HalfDensity V m) (v : Fin m → V) : mul μ ν v = μ v * ν v :=
  (rfl)

protected theorem mul_comm (μ ν : HalfDensity V m) : mul μ ν = mul ν μ :=
  Density.ext fun v ↦ by rw [mul_apply, mul_apply, _root_.mul_comm]

/-- The square of a half-density is a nonnegative density. -/
theorem mul_self_apply_nonneg (μ : HalfDensity V m) (v : Fin m → V) : 0 ≤ mul μ μ v := by
  rw [mul_apply]
  exact mul_self_nonneg _

/-- In top degree the product of two half-densities vanishes only when one of them does. -/
theorem mul_eq_zero_iff (b : Module.Basis (Fin m) ℝ V) {μ ν : HalfDensity V m} :
    mul μ ν = 0 ↔ μ = 0 ∨ ν = 0 := by
  rw [← Density.apply_basis_eq_zero_iff _ b, mul_apply, mul_eq_zero, apply_basis_eq_zero_iff,
    apply_basis_eq_zero_iff]

/-- In top degree two half-densities have the same square exactly when they agree up to sign. -/
theorem mul_self_eq_mul_self_iff (b : Module.Basis (Fin m) ℝ V) {μ ν : HalfDensity V m} :
    mul μ μ = mul ν ν ↔ μ = ν ∨ μ = -ν := by
  constructor
  · intro h
    have hb : μ b * μ b = ν b * ν b := by rw [← mul_apply, h, mul_apply]
    rcases _root_.mul_self_eq_mul_self_iff.1 hb with h | h
    · exact .inl (b.halfDensity_ext h)
    · exact .inr (b.halfDensity_ext (by rw [h, neg_apply]))
  · rintro (rfl | rfl)
    · rfl
    · exact Density.ext fun v ↦ by rw [mul_apply, mul_apply, neg_apply, neg_mul_neg]

end HalfDensity

/-! ### Square roots of densities -/

namespace Density

/-- The square root of a density: the half-density `v ↦ √(ρ v)`. Where `ρ` is negative it takes the
value zero. -/
noncomputable def sqrt (ρ : Density V m) : HalfDensity V m where
  toFun v := √(ρ v)
  map_comp T v := by
    simp only [comp_apply]
    exact Real.sqrt_mul (abs_nonneg _) _

@[simp]
theorem sqrt_apply (ρ : Density V m) (v : Fin m → V) : ρ.sqrt v = √(ρ v) :=
  (rfl)

/-- A nonnegative density is the square of its square root. -/
theorem mul_sqrt_self {ρ : Density V m} (hρ : ∀ v, 0 ≤ ρ v) :
    HalfDensity.mul ρ.sqrt ρ.sqrt = ρ :=
  ext fun v ↦ by rw [HalfDensity.mul_apply, sqrt_apply, Real.mul_self_sqrt (hρ v)]

/-- The square root of the square of a half-density is its absolute value. -/
theorem sqrt_mul_self_apply (μ : HalfDensity V m) (v : Fin m → V) :
    (HalfDensity.mul μ μ).sqrt v = |μ v| := by
  rw [sqrt_apply, HalfDensity.mul_apply, Real.sqrt_mul_self_eq_abs]

end Density

/-! ### Transport along linear equivalences -/

namespace HalfDensity

variable {V' V'' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup V''] [Module ℝ V'']

/-- The half-density `v ↦ μ (e⁻¹ ∘ v)` on `V'`, the underlying function of
`TauCeti.HalfDensity.map`. -/
private def mapAux (e : V ≃ₗ[ℝ] V') (μ : HalfDensity V m) : HalfDensity V' m :=
  ⟨fun v ↦ μ (e.symm ∘ v), fun T v ↦ by
    -- `e⁻¹ ∘ T = (e⁻¹ T e) ∘ e⁻¹`, and conjugation does not change the determinant.
    have h : ⇑e.symm ∘ (⇑T ∘ v) =
        ⇑((e.symm : V' →ₗ[ℝ] V) ∘ₗ T ∘ₗ (e : V →ₗ[ℝ] V')) ∘ (⇑e.symm ∘ v) := by
      funext i
      simp
    rw [h, comp_apply, ← LinearMap.det_conj T e.symm, LinearEquiv.symm_symm]⟩

/-- The transport `e_* μ` of a half-density along a linear equivalence `e : V ≃ V'`, a half-density
on `V'` with `(e_* μ) v = μ (e⁻¹ ∘ v)`. This is the half-density analogue of
`TauCeti.Density.map`. -/
noncomputable def map (e : V ≃ₗ[ℝ] V') : HalfDensity V m ≃ₗ[ℝ] HalfDensity V' m where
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
theorem map_apply (e : V ≃ₗ[ℝ] V') (μ : HalfDensity V m) (v : Fin m → V') :
    map e μ v = μ (e.symm ∘ v) :=
  (rfl)

@[simp]
theorem map_symm (e : V ≃ₗ[ℝ] V') :
    (map e).symm = (map e.symm : HalfDensity V' m ≃ₗ[ℝ] _) :=
  (rfl)

@[simp]
theorem map_refl : map (LinearEquiv.refl ℝ V) = LinearEquiv.refl ℝ (HalfDensity V m) :=
  (rfl)

theorem map_trans (e : V ≃ₗ[ℝ] V') (e' : V' ≃ₗ[ℝ] V'') :
    map (e.trans e') = ((map e).trans (map e') : HalfDensity V m ≃ₗ[ℝ] _) :=
  (rfl)

/-- Transport along a linear equivalence evaluates a half-density on the transported basis. -/
theorem map_apply_basis_map (e : V ≃ₗ[ℝ] V') (μ : HalfDensity V m)
    (b : Module.Basis (Fin m) ℝ V) : map e μ (b.map e) = μ b := by
  rw [map_apply]
  congr 1
  funext i
  simp

/-- Transport along an automorphism `f` of `V` scales a half-density by `(√|det f|)⁻¹`; compare
`TauCeti.Density.map_eq_abs_det_inv_smul`. -/
theorem map_eq_sqrt_abs_det_inv_smul (f : V ≃ₗ[ℝ] V) (μ : HalfDensity V m) :
    map f μ = (√|LinearMap.det (f : V →ₗ[ℝ] V)|)⁻¹ • μ := by
  ext v
  rw [map_apply, smul_apply, smul_eq_mul, ← LinearEquiv.coe_toLinearMap, comp_apply,
    LinearEquiv.det_coe_symm, abs_inv, Real.sqrt_inv]

/-- Transport along a linear equivalence is compatible with products of half-densities. -/
theorem map_mul (e : V ≃ₗ[ℝ] V') (μ ν : HalfDensity V m) :
    Density.map e (mul μ ν) = mul (map e μ) (map e ν) :=
  Density.ext fun v ↦ by
    rw [Density.map_apply, mul_apply, mul_apply, map_apply, map_apply]

end HalfDensity

end TauCeti
