/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm
public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Product
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# The minimal C*-tensor product

Let `A` and `B` be (possibly non-unital) C*-algebras. The minimal C*-norm `TauCeti.minTensorNorm`
is a C*-norm on `A ⊗[ℂ] B` (`TauCeti.minCStarTensorNorm A B`). The completion of `A ⊗[ℂ] B` in it
is the **minimal tensor product** `TauCeti.MinTensorProduct A B` (written A ⊗min B in the
literature; this file declares no notation for it), the C*-tensor product
`TauCeti.CStarTensorProduct` of the minimal norm, with the star homomorphism
`TauCeti.CStarTensorProduct.of (TauCeti.minCStarTensorNorm A B)` from `A ⊗[ℂ] B`, which is
injective, isometric for the minimal norm and has dense range.

**Spatial realization.** Representations `π : A → B(E)` and `ρ : B → B(F)` give the spatial
tensor homomorphism `a ⊗ b ↦ π a ⊗ ρ b` into `B(E ⊗₂ F)`, which is bounded by the minimal norm
and so extends to `TauCeti.MinTensorProduct.spatialTensorHom π ρ`. For faithful `π` and `ρ` it is
isometric (`TauCeti.MinTensorProduct.norm_spatialTensorHom`), by representation independence of
the spatial norm (`TauCeti.minTensorNorm_eq_norm_spatialTensorHom`). For closed concrete operator
algebras `A ⊆ B(E)` and `B ⊆ B(F)`, the minimal tensor product is isomorphic to the spatial
tensor product `NonUnitalStarSubalgebra.minTensor A B`, the closure of the image of `A ⊗[ℂ] B` in
`B(E ⊗₂ F)` (`NonUnitalStarSubalgebra.minTensorProductEquiv`).

**Functoriality.** Star homomorphisms `φ : A → A'` and `ψ : B → B'` give the star homomorphism
`TauCeti.MinTensorProduct.map φ ψ` extending `φ ⊗ ψ`, which is isometric, hence injective, when
`φ` and `ψ` are injective (`TauCeti.MinTensorProduct.norm_map`,
`TauCeti.MinTensorProduct.map_injective`), and surjective when `φ` and `ψ` are surjective
(`TauCeti.MinTensorProduct.map_surjective`). Its range is the closure of the image of the
algebraic tensor product (`TauCeti.MinTensorProduct.range_map`), and star isomorphisms induce
star isomorphisms (`TauCeti.MinTensorProduct.congr`).

**Comparison with the maximal tensor product.** Since `‖·‖_min ≤ ‖·‖_max`, the identity of
`A ⊗[ℂ] B` extends to the canonical star homomorphism
`TauCeti.MaxTensorProduct.toMin : TauCeti.MaxTensorProduct A B → TauCeti.MinTensorProduct A B`,
which is surjective (`TauCeti.MaxTensorProduct.toMin_surjective`): its range is closed, as for
every star homomorphism of C*-algebras, and dense. It is injective exactly when the two norms agree
on `A ⊗[ℂ] B` (`TauCeti.MaxTensorProduct.toMin_injective_iff`).

## Main declarations

* `TauCeti.minCStarTensorNorm A B`: the minimal norm as a C*-norm.
* `TauCeti.MinTensorProduct A B`: the completion of `A ⊗[ℂ] B` in it, a C*-algebra.
* `TauCeti.MinTensorProduct.tmulCLM A B`: the continuous bilinear map `(a, b) ↦ a ⊗ b`, of norm
  at most `1`.
* `TauCeti.MinTensorProduct.spatialTensorHom`: the spatial realization, isometric for faithful
  representations.
* `NonUnitalStarSubalgebra.minTensorProductEquiv`: `A ⊗min B ≃ A ⊗_min B` for closed concrete
  operator algebras.
* `TauCeti.MinTensorProduct.map`: functoriality.
* `TauCeti.MinTensorProduct.congr`: the star isomorphism induced by star isomorphisms.
* `TauCeti.MaxTensorProduct.toMin`: the canonical surjection `A ⊗max B → A ⊗min B`.

## Main statements

* `TauCeti.MinTensorProduct.map_injective`: `map φ ψ` is injective for injective `φ`, `ψ`.
* `TauCeti.MinTensorProduct.map_surjective`: `map φ ψ` is surjective for surjective `φ`, `ψ`.
* `TauCeti.MinTensorProduct.range_map`: the range of `map φ ψ` is the closure of the image of
  the algebraic tensor product.
* `TauCeti.MinTensorProduct.mul_map_mem_range`: if the ranges of `φ` and `ψ` absorb multiplication
  on the left, so does the range of `map φ ψ`.
* `TauCeti.MaxTensorProduct.toMin_injective_iff`: `A ⊗max B → A ⊗min B` is injective exactly
  when the minimal and maximal norms agree.
* `TauCeti.MinTensorProduct.dense_iUnion_range_map_of_directed`: maps `φ i : C i → A` whose
  ranges have dense union induce maps `C i ⊗min B → A ⊗min B` whose directed ranges have dense
  union.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.2.1–II.9.2.6.
* M. Takesaki, *Theory of Operator Algebras I*, Chapter IV, §4.
-/

public section

noncomputable section

open UniformSpace TensorProduct

universe u v

namespace TauCeti

variable (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The minimal norm `TauCeti.minTensorNorm` as a C*-norm on `A ⊗[ℂ] B`. -/
def minCStarTensorNorm : CStarTensorNorm A B where
  toFun := minTensorNorm A B
  map_zero' := minTensorNorm_zero
  add_le' := minTensorNorm_add_le
  neg' := minTensorNorm_neg
  eq_zero_of_map_eq_zero' _ := minTensorNorm_eq_zero_iff.1
  smul' := minTensorNorm_smul
  mul_le' := minTensorNorm_mul_le
  star_mul_self_le' x := (minTensorNorm_star_mul_self x).ge

@[simp]
theorem minCStarTensorNorm_apply (x : A ⊗[ℂ] B) : minCStarTensorNorm A B x = minTensorNorm A B x :=
  (rfl)

variable {A B} in
/-- The minimal C*-norm satisfies the cross-norm bound `‖a ⊗ b‖ ≤ ‖a‖ ‖b‖`. -/
theorem minCStarTensorNorm_tmul_le (a : A) (b : B) :
    minCStarTensorNorm A B (a ⊗ₜ b) ≤ ‖a‖ * ‖b‖ :=
  minTensorNorm_tmul_le a b

/-- The **minimal tensor product** of C*-algebras `A` and `B`: the completion of the
algebraic tensor product `A ⊗[ℂ] B` in the minimal C*-norm. It is a C*-algebra, and the
canonical map `TauCeti.CStarTensorProduct.of (TauCeti.minCStarTensorNorm A B)` from `A ⊗[ℂ] B` is
injective and isometric with dense range. -/
abbrev MinTensorProduct : Type (max u v) :=
  CStarTensorProduct (minCStarTensorNorm A B)

namespace MinTensorProduct

open CStarTensorProduct

variable {A B}

/-- `‖a ⊗ b‖ = ‖a‖ ‖b‖` in `MinTensorProduct A B`. -/
theorem norm_of_tmul (a : A) (b : B) :
    ‖of (minCStarTensorNorm A B) (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖ := by
  rw [norm_of, minCStarTensorNorm_apply, minTensorNorm_tmul]

variable (A B) in
/-- The continuous bilinear map `(a, b) ↦ a ⊗ b` into `MinTensorProduct A B`, of norm at most
`1`. -/
def tmulCLM : A →L[ℂ] B →L[ℂ] MinTensorProduct A B :=
  LinearMap.mkContinuous₂
    ((TensorProduct.mk ℂ A B).compr₂ (of (minCStarTensorNorm A B) : A ⊗[ℂ] B →ₗ[ℂ] _)) 1
    fun a b ↦ by simp

@[simp]
theorem tmulCLM_apply (a : A) (b : B) :
    tmulCLM A B a b = of (minCStarTensorNorm A B) (a ⊗ₜ b) := by
  simp [tmulCLM]

/-- `(a, b) ↦ a ⊗ b` is continuous into `MinTensorProduct A B`. -/
theorem continuous_of_tmul :
    Continuous fun p : A × B ↦ of (minCStarTensorNorm A B) (p.1 ⊗ₜ p.2) :=
  (tmulCLM A B).continuous₂.congr fun p ↦ tmulCLM_apply p.1 p.2

/-! ### The spatial realization -/

section Spatial

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The **spatial realization** of `MinTensorProduct A B` by representations `π : A → B(E)` and
`ρ : B → B(F)`: the extension of the spatial tensor homomorphism `a ⊗ b ↦ π a ⊗ ρ b` into
`B(E ⊗₂ F)`. It is isometric when `π` and `ρ` are faithful
(`TauCeti.MinTensorProduct.norm_spatialTensorHom`). -/
def spatialTensorHom (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)) :
    MinTensorProduct A B →⋆ₙₐ[ℂ] (Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F)) :=
  extend (π.spatialTensorHom ρ) (norm_spatialTensorHom_le_minTensorNorm π ρ)

@[simp]
theorem spatialTensorHom_of (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F))
    (x : A ⊗[ℂ] B) :
    spatialTensorHom π ρ (of (minCStarTensorNorm A B) x) = π.spatialTensorHom ρ x :=
  extend_of _ _ x

/-- For faithful representations the spatial realization of `MinTensorProduct A B` is
isometric. -/
theorem norm_spatialTensorHom {π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)} {ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)}
    (hπ : Function.Injective π) (hρ : Function.Injective ρ) (u : MinTensorProduct A B) :
    ‖spatialTensorHom π ρ u‖ = ‖u‖ :=
  norm_extend _ (fun x ↦ (minTensorNorm_eq_norm_spatialTensorHom hπ hρ x).symm) u

/-- For faithful representations the spatial realization of `MinTensorProduct A B` is
injective. -/
theorem spatialTensorHom_injective {π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)} {ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)}
    (hπ : Function.Injective π) (hρ : Function.Injective ρ) :
    Function.Injective (spatialTensorHom π ρ) :=
  extend_injective _ fun x ↦ (minTensorNorm_eq_norm_spatialTensorHom hπ hρ x).symm

end Spatial

/-! ### Functoriality -/

section Map

variable {A' B' A'' B'' : Type*} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
  [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra B'']

open Algebra.TensorProduct (mapNonUnitalStarAlgHom mapNonUnitalStarAlgHom_tmul)
open scoped _root_.CStarAlgebra

/-- **Functoriality of the minimal tensor product**: star homomorphisms `φ : A → A'` and
`ψ : B → B'` extend `φ ⊗ ψ` to a star homomorphism
`MinTensorProduct A B → MinTensorProduct A' B'`. -/
def map (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    MinTensorProduct A B →⋆ₙₐ[ℂ] MinTensorProduct A' B' :=
  extend ((of (minCStarTensorNorm A' B')).comp (mapNonUnitalStarAlgHom φ ψ)) fun x ↦ by
    rw [NonUnitalStarAlgHom.comp_apply, norm_of]
    exact minTensorNorm_mapNonUnitalStarAlgHom_le φ ψ x

@[simp]
theorem map_of (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (x : A ⊗[ℂ] B) :
    map φ ψ (of (minCStarTensorNorm A B) x) =
      of (minCStarTensorNorm A' B') (mapNonUnitalStarAlgHom φ ψ x) :=
  extend_of _ _ x

theorem map_of_tmul (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (a : A) (b : B) :
    map φ ψ (of (minCStarTensorNorm A B) (a ⊗ₜ b)) =
      of (minCStarTensorNorm A' B') (φ a ⊗ₜ ψ b) := by
  rw [map_of, mapNonUnitalStarAlgHom_tmul]

/-- For injective `φ` and `ψ`, `map φ ψ` is isometric. -/
theorem norm_map {φ : A →⋆ₙₐ[ℂ] A'} {ψ : B →⋆ₙₐ[ℂ] B'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (u : MinTensorProduct A B) : ‖map φ ψ u‖ = ‖u‖ :=
  norm_extend _ (fun x ↦ by
    rw [NonUnitalStarAlgHom.comp_apply, norm_of, minCStarTensorNorm_apply,
      minCStarTensorNorm_apply, minTensorNorm_mapNonUnitalStarAlgHom hφ hψ]) u

/-- **The minimal tensor product preserves injectivity**: for injective `φ` and `ψ`, `map φ ψ` is
injective. -/
theorem map_injective {φ : A →⋆ₙₐ[ℂ] A'} {ψ : B →⋆ₙₐ[ℂ] B'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : Function.Injective (map φ ψ) :=
  extend_injective _ fun x ↦ by simpa using norm_map hφ hψ (of _ x)

/-- For injective `φ`, `map φ id` is injective. -/
theorem map_injective_left {φ : A →⋆ₙₐ[ℂ] A'} (hφ : Function.Injective φ) :
    Function.Injective (map φ (NonUnitalStarAlgHom.id ℂ B)) :=
  map_injective hφ (by simpa using Function.injective_id)

/-- For injective `ψ`, `map id ψ` is injective. -/
theorem map_injective_right {ψ : B →⋆ₙₐ[ℂ] B'} (hψ : Function.Injective ψ) :
    Function.Injective (map (NonUnitalStarAlgHom.id ℂ A) ψ) :=
  map_injective (by simpa using Function.injective_id) hψ

@[simp]
theorem map_id :
    map (NonUnitalStarAlgHom.id ℂ A) (NonUnitalStarAlgHom.id ℂ B) =
      NonUnitalStarAlgHom.id ℂ (MinTensorProduct A B) :=
  starAlgHom_ext fun a b ↦ by simp

theorem map_comp (φ' : A' →⋆ₙₐ[ℂ] A'') (ψ' : B' →⋆ₙₐ[ℂ] B'') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') : map (φ'.comp φ) (ψ'.comp ψ) = (map φ' ψ').comp (map φ ψ) :=
  starAlgHom_ext fun a b ↦ by simp

/-- Composition of the maps of minimal tensor products, elementwise. -/
theorem map_map (φ' : A' →⋆ₙₐ[ℂ] A'') (ψ' : B' →⋆ₙₐ[ℂ] B'') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') (u : MinTensorProduct A B) :
    map φ' ψ' (map φ ψ u) = map (φ'.comp φ) (ψ'.comp ψ) u := by
  rw [map_comp, NonUnitalStarAlgHom.comp_apply]

/-- If `φ` factors through `φ'` and `ψ` factors through `ψ'`, the range of `map φ ψ` lies in the
range of `map φ' ψ'`. -/
theorem range_map_le_of_comp_eq {φ : A →⋆ₙₐ[ℂ] A''} {φ' : A' →⋆ₙₐ[ℂ] A''} {ψ : B →⋆ₙₐ[ℂ] B''}
    {ψ' : B' →⋆ₙₐ[ℂ] B''} {g : A →⋆ₙₐ[ℂ] A'} {k : B →⋆ₙₐ[ℂ] B'} (hφ : φ'.comp g = φ)
    (hψ : ψ'.comp k = ψ) : (map φ ψ).range ≤ (map φ' ψ').range := by
  subst hφ hψ
  rw [map_comp]
  exact NonUnitalStarAlgHom.range_comp_le_range _ _

/-- `map φ id` and `map id ψ` commute. -/
theorem map_id_map_comm (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (u : MinTensorProduct A B) :
    map φ (NonUnitalStarAlgHom.id ℂ B') (map (NonUnitalStarAlgHom.id ℂ A) ψ u) =
      map (NonUnitalStarAlgHom.id ℂ A') ψ (map φ (NonUnitalStarAlgHom.id ℂ B) u) := by
  simp only [map_map, NonUnitalStarAlgHom.id_comp, NonUnitalStarAlgHom.comp_id]

/-- Star isomorphisms `e : A ≃ A'` and `f : B ≃ B'` induce a star isomorphism
`A ⊗min B ≃ A' ⊗min B'`, sending `a ⊗ b` to `e a ⊗ f b`. -/
def congr (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') :
    MinTensorProduct A B ≃⋆ₐ[ℂ] MinTensorProduct A' B' :=
  .ofNonUnitalStarAlgHom (map e.toNonUnitalStarAlgHom f.toNonUnitalStarAlgHom)
    (map e.symm.toNonUnitalStarAlgHom f.symm.toNonUnitalStarAlgHom)
    (starAlgHom_ext fun a b ↦ by simp) (starAlgHom_ext fun a b ↦ by simp)

/-- The induced isomorphism is the map induced by the underlying star homomorphisms. -/
@[simp]
theorem congr_apply (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') (x : MinTensorProduct A B) :
    congr e f x = map e.toNonUnitalStarAlgHom f.toNonUnitalStarAlgHom x :=
  (rfl)

/-- The inverse of the induced isomorphism is induced by the inverses. -/
@[simp]
theorem congr_symm (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') :
    (congr e f).symm = congr e.symm f.symm :=
  StarAlgEquiv.symm_ofNonUnitalStarAlgHom _ _ _ _

/-- The identities induce the identity. -/
@[simp]
theorem congr_refl :
    congr (.refl ℂ A) (.refl ℂ B) = StarAlgEquiv.refl ℂ (MinTensorProduct A B) :=
  StarAlgEquiv.ext fun x ↦ by simp

/-- The isomorphism induced by composites is the composite of the induced isomorphisms. -/
theorem congr_trans (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') (e' : A' ≃⋆ₐ[ℂ] A'')
    (f' : B' ≃⋆ₐ[ℂ] B'') : (congr e f).trans (congr e' f') = congr (e.trans e') (f.trans f') :=
  StarAlgEquiv.ext fun x ↦ by simp [map_map]

/-- `map 0 ψ = 0`. -/
@[simp]
theorem map_zero_left (ψ : B →⋆ₙₐ[ℂ] B') :
    map (0 : A →⋆ₙₐ[ℂ] A') ψ = 0 :=
  starAlgHom_ext fun a b ↦ by simp

/-- `map φ 0 = 0`. -/
@[simp]
theorem map_zero_right (φ : A →⋆ₙₐ[ℂ] A') :
    map φ (0 : B →⋆ₙₐ[ℂ] B') = 0 :=
  starAlgHom_ext fun a b ↦ by simp

/-- The range of `map φ ψ` is the closure of the image of `A ⊗[ℂ] B`, that is, of
`φ(A) ⊗ ψ(B)`. -/
theorem range_map (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    Set.range (map φ ψ) =
      closure (Set.range fun x ↦ of (minCStarTensorNorm A' B') (mapNonUnitalStarAlgHom φ ψ x)) := by
  refine subset_antisymm ?_ <| closure_minimal ?_ (map φ ψ).isClosed_setRange
  · have hc : Continuous (map φ ψ) := map_continuous _
    refine (hc.range_subset_closure_image_dense denseRange_of).trans ?_
    rw [← Set.range_comp]
    exact closure_mono fun _ ⟨x, hx⟩ ↦ ⟨x, (map_of φ ψ x).symm.trans hx⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨of _ x, map_of φ ψ x⟩

/-- If the ranges of `φ` and `ψ` absorb multiplication on the left, so does that of `φ ⊗ ψ`. -/
theorem mul_map_mem_range {φ : A →⋆ₙₐ[ℂ] A'} {ψ : B →⋆ₙₐ[ℂ] B'} (hφ : ∀ x a, x * φ a ∈ Set.range φ)
    (hψ : ∀ y b, y * ψ b ∈ Set.range ψ) (x : MinTensorProduct A' B') (u : MinTensorProduct A B) :
    x * map φ ψ u ∈ Set.range (map φ ψ) := by
  let R := (map φ ψ).range.toNonUnitalSubalgebra.toSubmodule
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le (R := R)
    (.mul ℂ _ x ∘L ⟨map φ ψ, map_continuous _⟩) (map φ ψ).isClosed_setRange (s := .univ)
    (t := .univ) (by simp) (by simp) (fun a _ b _ ↦ ?_) u
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le (R := R)
    ((ContinuousLinearMap.mul ℂ _).flip (map φ ψ (of _ (a ⊗ₜ b)))) (map φ ψ).isClosed_setRange
    (s := .univ) (t := .univ) (by simp) (by simp) (fun a' _ b' _ ↦ ?_) x
  obtain ⟨c, hc⟩ := hφ a' a
  obtain ⟨d, hd⟩ := hψ b' b
  exact ⟨of _ (c ⊗ₜ d), (map_of_tmul φ ψ c d).trans (by simp [← map_mul, hc, hd])⟩

/-- For surjective `φ` and `ψ`, `map φ ψ` is surjective. -/
theorem map_surjective {φ : A →⋆ₙₐ[ℂ] A'} {ψ : B →⋆ₙₐ[ℂ] B'} (hφ : Function.Surjective φ)
    (hψ : Function.Surjective ψ) : Function.Surjective (map φ ψ) := by
  have h : Function.Surjective (mapNonUnitalStarAlgHom φ ψ) := by
    rw [Algebra.TensorProduct.coe_mapNonUnitalStarAlgHom]
    exact TensorProduct.map_surjective hφ hψ
  exact extend_surjective _ _ <| by
    rw [DenseRange, NonUnitalStarAlgHom.coe_comp, h.range_comp]
    exact denseRange_of

/-- If the ranges of `φ i : C i → A` have dense union and the ranges of the induced maps
`map (φ i) id : C i ⊗min B → A ⊗min B` are directed, then the ranges of the induced maps have
dense union in `A ⊗min B`. -/
theorem dense_iUnion_range_map_of_directed {ι : Type*} [Nonempty ι] {C : ι → Type*}
    [∀ i, NonUnitalCStarAlgebra (C i)] (φ : ∀ i, C i →⋆ₙₐ[ℂ] A)
    (hdir : Directed (· ≤ ·) fun i ↦ (map (φ i) (NonUnitalStarAlgHom.id ℂ B)).range)
    (hd : Dense (⋃ i, Set.range (φ i))) :
    Dense (⋃ i, Set.range (map (φ i) (NonUnitalStarAlgHom.id ℂ B))) := by
  set S := fun i ↦ (map (φ i) (NonUnitalStarAlgHom.id ℂ B)).range
  have hU : (⋃ i, Set.range (map (φ i) (NonUnitalStarAlgHom.id ℂ B))) =
      ((⨆ i, S i : NonUnitalStarSubalgebra ℂ _) : Set _) := by
    rw [NonUnitalStarSubalgebra.coe_iSup_of_directed hdir]
    simp [S, NonUnitalStarAlgHom.coe_range]
  rw [hU]
  set U := (⨆ i, S i : NonUnitalStarSubalgebra ℂ _)
  have htmul (a : A) (b : B) :
      of (minCStarTensorNorm A B) (a ⊗ₜ[ℂ] b) ∈ closure (U : Set _) := by
    let g : A →+ MinTensorProduct A B :=
      (of (minCStarTensorNorm A B) : A ⊗[ℂ] B →+ MinTensorProduct A B).comp
        ((TensorProduct.mk ℂ A B).flip b).toAddMonoidHom
    have hg : Continuous g := AddMonoidHomClass.continuous_of_bound g ‖b‖ fun a ↦ by
      simp [g, mul_comm]
    refine map_mem_closure (f := ⇑g) hg (hd a) ?_
    rintro _ ⟨_, ⟨i, rfl⟩, a, rfl⟩
    exact le_iSup S i ⟨of _ (a ⊗ₜ b), map_of_tmul _ _ a b⟩
  have hrange : Set.range (of (minCStarTensorNorm A B)) ⊆ closure (U : Set _) := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact htmul a b
    | add x y hx hy =>
      rw [map_add]
      exact U.topologicalClosure.add_mem hx hy
  exact fun u ↦ closure_minimal hrange isClosed_closure (denseRange_of u)

end Map

end MinTensorProduct

/-! ### The canonical surjection from the maximal tensor product -/

namespace MaxTensorProduct

open CStarTensorProduct

variable {A B}

/-- The canonical star homomorphism `MaxTensorProduct A B → MinTensorProduct A B`, extending the
identity of `A ⊗[ℂ] B`; it is bounded because `‖·‖_min ≤ ‖·‖_max`. -/
def toMin : MaxTensorProduct A B →⋆ₙₐ[ℂ] MinTensorProduct A B :=
  extend (of (minCStarTensorNorm A B)) fun x ↦ by
    rw [norm_of, minCStarTensorNorm_apply, maxCStarTensorNorm_apply]
    exact minTensorNorm_le_maxTensorNorm x

@[simp]
theorem toMin_of (x : A ⊗[ℂ] B) :
    toMin (of (maxCStarTensorNorm A B) x) = of (minCStarTensorNorm A B) x :=
  extend_of _ _ x

/-- **The canonical map `A ⊗max B → A ⊗min B` is surjective.** -/
theorem toMin_surjective : Function.Surjective (toMin (A := A) (B := B)) :=
  extend_surjective _ _ denseRange_of

/-- The canonical map `A ⊗max B → A ⊗min B` is injective exactly when the minimal and maximal
norms agree on `A ⊗[ℂ] B`. -/
theorem toMin_injective_iff : Function.Injective (toMin (A := A) (B := B)) ↔
    ∀ x : A ⊗[ℂ] B, minTensorNorm A B x = maxTensorNorm A B x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ extend_injective _ fun y ↦ by
    rw [norm_of, minCStarTensorNorm_apply, maxCStarTensorNorm_apply, h]⟩
  have := NonUnitalStarAlgHom.norm_map toMin h (of (maxCStarTensorNorm A B) x)
  rwa [toMin_of, norm_of, norm_of, minCStarTensorNorm_apply, maxCStarTensorNorm_apply] at this

end MaxTensorProduct

end TauCeti

/-! ### Closed concrete operator algebras -/

namespace NonUnitalStarSubalgebra

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (A : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E)) (B : NonUnitalStarSubalgebra ℂ (F →L[ℂ] F))

variable [IsClosed (A : Set (E →L[ℂ] E))] [IsClosed (B : Set (F →L[ℂ] F))]

/-- The star homomorphism `MinTensorProduct A B → A ⊗_min B` extending the identity of
`A ⊗[ℂ] B`, for closed concrete operator algebras. -/
def minTensorProductToMinTensor : MinTensorProduct A B →⋆ₙₐ[ℂ] minTensor A B :=
  CStarTensorProduct.extend (toMinTensor A B) fun x ↦ (norm_toMinTensor_eq_minTensorNorm A B x).le

@[simp]
theorem minTensorProductToMinTensor_of (x : A ⊗[ℂ] B) :
    minTensorProductToMinTensor A B (CStarTensorProduct.of (minCStarTensorNorm A B) x) =
      toMinTensor A B x :=
  CStarTensorProduct.extend_of _ _ x

/-- The map `MinTensorProduct A B → A ⊗_min B` is isometric. -/
theorem norm_minTensorProductToMinTensor (u : MinTensorProduct A B) :
    ‖minTensorProductToMinTensor A B u‖ = ‖u‖ :=
  CStarTensorProduct.norm_extend _ (norm_toMinTensor_eq_minTensorNorm A B) u

theorem minTensorProductToMinTensor_bijective :
    Function.Bijective (minTensorProductToMinTensor A B) :=
  ⟨CStarTensorProduct.extend_injective _ (norm_toMinTensor_eq_minTensorNorm A B),
    CStarTensorProduct.extend_surjective _ _ (denseRange_toMinTensor A B)⟩

/-- For closed concrete operator algebras `A ⊆ B(E)` and `B ⊆ B(F)`, the minimal tensor product
`A ⊗min B` is isomorphic to the spatial tensor product `A ⊗_min B ⊆ B(E ⊗₂ F)`, compatibly with
the maps from `A ⊗[ℂ] B`. -/
def minTensorProductEquiv : MinTensorProduct A B ≃⋆ₐ[ℂ] minTensor A B :=
  StarAlgEquiv.ofBijective (minTensorProductToMinTensor A B)
    (minTensorProductToMinTensor_bijective A B)

@[simp]
theorem minTensorProductEquiv_of (x : A ⊗[ℂ] B) :
    minTensorProductEquiv A B (CStarTensorProduct.of (minCStarTensorNorm A B) x) =
      toMinTensor A B x :=
  minTensorProductToMinTensor_of A B x

end NonUnitalStarSubalgebra
