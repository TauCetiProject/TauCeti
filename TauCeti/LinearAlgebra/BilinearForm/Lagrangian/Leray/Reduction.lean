/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The Leray quadratic form of a triple of Lagrangians

Let `B` be a nondegenerate reflexive form on a finite-dimensional vector space `W`, and let
`L₀`, `L₁`, `L₂` be Lagrangians (`B.orthogonal L = L`). They need not be pairwise transverse.
Their **Leray radical** `R = (L₀ ∩ L₁) + (L₁ ∩ L₂) + (L₂ ∩ L₀)` (`Submodule.lerayRadical`) is
isotropic, and on the symplectic normal space `R^⊥ ⧸ R` (`LinearMap.SymplecticNormal B R`) the
images `L'ᵢ = ((Lᵢ ∩ R^⊥) + R) ⧸ R` of the three Lagrangians
(`LinearMap.symplecticNormalSubmodule`) are pairwise complementary
(`LinearMap.BilinForm.isCompl_symplecticNormalSubmodule_lerayRadical`). This is the
reduction of a general triple to a transverse one.

The **Leray form** of the triple (`LinearMap.BilinForm.lerayForm`) is the Leray graph form
`y ↦ ½ B(y, T y)` of the reduced triple, a quadratic form on `L'₁`
(`LinearMap.BilinForm.lerayForm_eq_lerayGraphForm`). In terms of the original space: for
`y ∈ L₁ ∩ R^⊥` and any `z ∈ L₀` with `y + z ∈ L₂ + R`, its value at the class of `y` is
`½ B(y, z)` (`LinearMap.BilinForm.lerayForm_mk`), and such a `z` exists
(`LinearMap.BilinForm.exists_lerayForm_mk_eq`). For an alternating `B`, the Leray form is
nondegenerate (`LinearMap.BilinForm.nondegenerate_polarBilin_lerayForm`), so it is a
nondegenerate quadratic space attached to every triple of Lagrangians, as needed for the Weil index
of the triple.

When `L₀` and `L₂` are transverse, the Leray form at the class of `y ∈ L₁ ∩ R^⊥` is the Leray
graph form of the triple at `y` (`LinearMap.BilinForm.lerayForm_mk_eq_lerayGraphForm`); for a
pairwise transverse triple `R = 0` (`Submodule.lerayRadical_eq_bot`). An isometry `e` induces an
isometry `[y] ↦ [e y]` from the Leray form of a triple to that of its image
(`LinearMap.BilinForm.lerayFormIsometryEquiv`, `LinearMap.BilinForm.lerayForm_map`). If
`L₁ ⊆ L₀`, then `L'₁ = 0` and the Leray form is zero
(`LinearMap.BilinForm.lerayForm_eq_zero_of_le`).

## Main definitions

* `Submodule.lerayRadical L₀ L₁ L₂`: the submodule `(L₀ ∩ L₁) + (L₁ ∩ L₂) + (L₂ ∩ L₀)`.
* `LinearMap.BilinForm.lerayForm`: the Leray quadratic form of a triple of Lagrangians.
* `LinearMap.BilinForm.lerayFormIsometryEquiv`: the isometry of Leray forms induced by an isometry.

## Main results

* `Submodule.lerayRadical_le_orthogonalBilin`: the Leray radical of isotropic submodules is
  isotropic.
* `LinearMap.BilinForm.isCompl_symplecticNormalSubmodule_lerayRadical`: the reduced Lagrangians
  are pairwise complementary.
* `LinearMap.BilinForm.lerayForm_mk`, `LinearMap.BilinForm.exists_lerayForm_mk_eq`: the values
  of the Leray form.
* `LinearMap.BilinForm.nondegenerate_polarBilin_lerayForm`: the Leray form is nondegenerate.
* `LinearMap.BilinForm.lerayForm_mk_eq_lerayGraphForm`: when `L₀` and `L₂` are transverse it is
  the Leray graph form.
* `LinearMap.BilinForm.lerayForm_map`: invariance under isometries.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.3, pp. 11–13.
-/

public section

open Submodule TauCeti
open LinearMap (BilinForm)

namespace Submodule

variable {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W] {L₀ L₁ L₂ : Submodule R W}

variable (L₀ L₁ L₂) in
/-- The **Leray radical** `(L₀ ∩ L₁) + (L₁ ∩ L₂) + (L₂ ∩ L₀)` of a triple of submodules. The Leray
form of a triple of Lagrangians lives on the symplectic normal space of this submodule. -/
def lerayRadical : Submodule R W :=
  L₀ ⊓ L₁ ⊔ L₁ ⊓ L₂ ⊔ L₂ ⊓ L₀

theorem lerayRadical_def : lerayRadical L₀ L₁ L₂ = L₀ ⊓ L₁ ⊔ L₁ ⊓ L₂ ⊔ L₂ ⊓ L₀ :=
  (rfl)

/-- The Leray radical is invariant under cyclic permutation of the triple. -/
theorem lerayRadical_rotate : lerayRadical L₁ L₂ L₀ = lerayRadical L₀ L₁ L₂ := by
  simp only [lerayRadical_def]
  ac_rfl

/-- The Leray radical is invariant under exchanging the last two submodules of the triple. -/
theorem lerayRadical_swap : lerayRadical L₀ L₂ L₁ = lerayRadical L₀ L₁ L₂ := by
  simp only [lerayRadical_def, inf_comm L₂ L₁, inf_comm L₀ L₂, inf_comm L₁ L₀]
  ac_rfl

/-- `L₀ ∩ L₁` is contained in the Leray radical. -/
theorem inf_le_lerayRadical : L₀ ⊓ L₁ ≤ lerayRadical L₀ L₁ L₂ :=
  le_sup_left.trans le_sup_left

/-- The Leray radical is spanned by its intersections with `L₀` and `L₁`. -/
theorem lerayRadical_le_inf_sup_inf :
    lerayRadical L₀ L₁ L₂ ≤ L₀ ⊓ lerayRadical L₀ L₁ L₂ ⊔ L₁ ⊓ lerayRadical L₀ L₁ L₂ := by
  have h₀₁ : L₀ ⊓ L₁ ≤ lerayRadical L₀ L₁ L₂ := inf_le_lerayRadical
  have h₁₂ : L₁ ⊓ L₂ ≤ lerayRadical L₀ L₁ L₂ := le_sup_right.trans le_sup_left
  have h₂₀ : L₂ ⊓ L₀ ≤ lerayRadical L₀ L₁ L₂ := le_sup_right
  refine sup_le (sup_le ?_ ?_) ?_
  · exact le_sup_of_le_left (le_inf inf_le_left h₀₁)
  · exact le_sup_of_le_right (le_inf inf_le_left h₁₂)
  · exact le_sup_of_le_left (le_inf inf_le_right h₂₀)

variable (L₀ L₂) in
/-- The Leray radical of a triple whose first two submodules agree is that submodule. -/
@[simp]
theorem lerayRadical_self_left : lerayRadical L₀ L₀ L₂ = L₀ := by
  simp [lerayRadical_def]

variable (L₀ L₁) in
/-- The Leray radical of a triple whose last two submodules agree is that submodule. -/
@[simp]
theorem lerayRadical_self_right : lerayRadical L₀ L₁ L₁ = L₁ := by
  rw [← lerayRadical_rotate, lerayRadical_self_left]

variable (L₀ L₁) in
/-- The Leray radical of a triple whose first and last submodules agree is that submodule. -/
@[simp]
theorem lerayRadical_self_left_right : lerayRadical L₀ L₁ L₀ = L₀ := by
  rw [lerayRadical_rotate, lerayRadical_self_left]

/-- The Leray radical of a pairwise transverse triple is zero. -/
theorem lerayRadical_eq_bot (h₀₁ : Disjoint L₀ L₁) (h₁₂ : Disjoint L₁ L₂) (h₂₀ : Disjoint L₂ L₀) :
    lerayRadical L₀ L₁ L₂ = ⊥ := by
  rw [lerayRadical_def, h₀₁.eq_bot, h₁₂.eq_bot, h₂₀.eq_bot, sup_bot_eq, sup_bot_eq]

/-- An injective linear map carries the Leray radical of a triple to the Leray radical of the
image triple. -/
theorem map_lerayRadical {W' : Type*} [AddCommGroup W'] [Module R W'] {f : W →ₗ[R] W'}
    (hf : Function.Injective f) :
    (lerayRadical L₀ L₁ L₂).map f = lerayRadical (L₀.map f) (L₁.map f) (L₂.map f) := by
  simp only [lerayRadical_def, map_sup, map_inf _ hf]

end Submodule

namespace Submodule

variable {R W Q : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W] [AddCommMonoid Q]
  [Module R Q] {L₀ L₁ L₂ : Submodule R W}

/-- **The Leray radical is isotropic.** If `L₀`, `L₁`, `L₂` are isotropic for a bilinear map `B`,
so is their Leray radical: each two of its three summands lie in a common `Lᵢ`. -/
theorem lerayRadical_le_orthogonalBilin {B : W →ₗ[R] W →ₗ[R] Q}
    (h₀ : L₀ ≤ L₀.orthogonalBilin B) (h₁ : L₁ ≤ L₁.orthogonalBilin B)
    (h₂ : L₂ ≤ L₂.orthogonalBilin B) :
    lerayRadical L₀ L₁ L₂ ≤ (lerayRadical L₀ L₁ L₂).orthogonalBilin B := by
  have key {P P' L : Submodule R W} (hL : L ≤ L.orthogonalBilin B) (hP : P ≤ L) (hP' : P' ≤ L) :
      P ≤ P'.orthogonalBilin B :=
    (hP.trans hL).trans (orthogonalBilin_le hP')
  simp only [lerayRadical_def, orthogonalBilin_sup, le_inf_iff, sup_le_iff]
  -- Each of the nine pairs of summands lies in a common `Lᵢ`.
  and_intros <;>
    first
    | exact key h₀ (by first | exact inf_le_left | exact inf_le_right)
        (by first | exact inf_le_left | exact inf_le_right)
    | exact key h₁ (by first | exact inf_le_left | exact inf_le_right)
        (by first | exact inf_le_left | exact inf_le_right)
    | exact key h₂ (by first | exact inf_le_left | exact inf_le_right)
        (by first | exact inf_le_left | exact inf_le_right)

end Submodule

namespace LinearMap.BilinForm

/-- Let `L₀`, `L₁`, `L₂` be isotropic for a bilinear form `B`, with Leray radical `R`. If
`y ∈ R^⊥` and `z ∈ L₀` satisfy `y + z ∈ L₂ + R`, then `z ∈ R^⊥`. -/
theorem mem_orthogonal_lerayRadical_of_add_mem {R W : Type*} [CommSemiring R] [AddCommMonoid W]
    [Module R W] {B : BilinForm R W} {L₀ L₁ L₂ : Submodule R W} (h₀ : L₀ ≤ B.orthogonal L₀)
    (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂) {y z : W}
    (hyR : y ∈ B.orthogonal (lerayRadical L₀ L₁ L₂)) (hz : z ∈ L₀)
    (hyz : y + z ∈ L₂ ⊔ lerayRadical L₀ L₁ L₂) :
    z ∈ B.orthogonal (lerayRadical L₀ L₁ L₂) := by
  have hR := lerayRadical_le_orthogonalBilin (B := B) h₀ h₁ h₂
  -- `z ∈ L₀` is orthogonal to `L₀ ∩ L₁` and `L₂ ∩ L₀` by isotropy of `L₀`, and to `n ∈ L₁ ∩ L₂`
  -- as `B n z = B n (y + z) - B n y`, where `L₂ + R` and `y` are orthogonal to `n`.
  rw [mem_orthogonal_iff]
  intro n hn
  rw [lerayRadical_def] at hn
  obtain ⟨n', hn', n₃, hn₃, rfl⟩ := mem_sup.mp hn
  obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := mem_sup.mp hn'
  have hn₂R : n₂ ∈ lerayRadical L₀ L₁ L₂ := mem_sup_left (mem_sup_right hn₂)
  obtain ⟨l, hl, r, hr, hlr⟩ := mem_sup.mp hyz
  have e₁ : B n₁ z = 0 := h₀ hz n₁ hn₁.1
  have e₂ : B n₂ (y + z) = 0 := by
    rw [← hlr, map_add, h₂ hl n₂ hn₂.2, hR hr n₂ hn₂R, add_zero]
  have e₃ : B n₃ z = 0 := h₀ hz n₃ hn₃.2
  rw [map_add, hyR n₂ hn₂R, zero_add] at e₂
  simp only [map_add, LinearMap.add_apply, e₁, e₂, e₃, add_zero]

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {B : BilinForm K W} {L₀ L₁ L₂ : Submodule K W}

/-- **The reduced Lagrangians are complementary.** For Lagrangians `L₀`, `L₂` and an isotropic
`L₁` of a nondegenerate form, the images of `L₀` and `L₂` in the symplectic normal space of the
Leray radical are complementary. Since the Leray radical is symmetric in the triple, the same
holds for every pair of Lagrangians of the triple. -/
theorem isCompl_symplecticNormalSubmodule_lerayRadical (hnd : B.Nondegenerate)
    (h₀ : B.orthogonal L₀ = L₀) (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : B.orthogonal L₂ = L₂) :
    IsCompl (symplecticNormalSubmodule B (lerayRadical L₀ L₁ L₂) L₀)
      (symplecticNormalSubmodule B (lerayRadical L₀ L₁ L₂) L₂) := by
  have hdec : lerayRadical L₀ L₁ L₂ ≤
      L₀ ⊓ lerayRadical L₀ L₁ L₂ ⊔ L₂ ⊓ lerayRadical L₀ L₁ L₂ := by
    have := lerayRadical_le_inf_sup_inf (L₀ := L₂) (L₁ := L₀) (L₂ := L₁)
    rwa [lerayRadical_rotate, lerayRadical_rotate, sup_comm] at this
  have hinf : L₀ ⊓ L₂ ≤ lerayRadical L₀ L₁ L₂ := by
    rw [inf_comm, ← lerayRadical_rotate, ← lerayRadical_rotate]
    exact inf_le_lerayRadical
  -- `R^⊥ ⊆ (L₀ ∩ L₂)^⊥ = L₀^⊥ + L₂^⊥ = L₀ + L₂`.
  have hspan : B.orthogonal (lerayRadical L₀ L₁ L₂) ≤ L₀ ⊔ L₂ := by
    have := orthogonal_le (B := B) hinf
    rwa [orthogonal_inf B hnd, h₀, h₂] at this
  exact ⟨disjoint_symplecticNormalSubmodule
      (lerayRadical_le_orthogonalBilin h₀.ge h₁ h₂.ge) hinf hdec,
    codisjoint_symplecticNormalSubmodule h₀.ge h₂.ge hdec hspan⟩

variable [Invertible (2 : K)]

/-- The **Leray form** of a triple `(L₀, L₁, L₂)` of Lagrangians of a nondegenerate reflexive form:
the Leray graph form `y ↦ ½ B(y, T y)` of the images of the triple in the symplectic normal space
`R^⊥ ⧸ R` of the Leray radical `R = (L₀ ∩ L₁) + (L₁ ∩ L₂) + (L₂ ∩ L₀)`, a quadratic form on the
image of `L₁`. For `L₁` only isotropy is needed. -/
noncomputable def lerayForm (hB : LinearMap.IsRefl B) (hnd : B.Nondegenerate)
    (h₀ : B.orthogonal L₀ = L₀) (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : B.orthogonal L₂ = L₂) :
    QuadraticForm K (symplecticNormalSubmodule B (lerayRadical L₀ L₁ L₂) L₁) :=
  lerayGraphForm (hB.symplecticNormalForm _)
    (isCompl_symplecticNormalSubmodule_lerayRadical hnd h₀ h₁ h₂) _

variable {hB : LinearMap.IsRefl B} {hnd : B.Nondegenerate} {h₀ : B.orthogonal L₀ = L₀}
  {h₁ : L₁ ≤ B.orthogonal L₁} {h₂ : B.orthogonal L₂ = L₂}

/-- **Reduction to a transverse triple.** The Leray form of a triple is the Leray graph form of its
image in the symplectic normal space of the Leray radical. -/
theorem lerayForm_eq_lerayGraphForm :
    lerayForm hB hnd h₀ h₁ h₂ = lerayGraphForm (hB.symplecticNormalForm _)
      (isCompl_symplecticNormalSubmodule_lerayRadical hnd h₀ h₁ h₂) _ :=
  (rfl)

/-- **Values of the Leray form.** For `y ∈ L₁ ∩ R^⊥` and `z ∈ L₀` with `y + z ∈ L₂ + R`, where `R`
is the Leray radical, the Leray form at the class of `y` is `½ B(y, z)`. Such a `z` lies in `R^⊥`
(`LinearMap.BilinForm.mem_orthogonal_lerayRadical_of_add_mem`). -/
theorem lerayForm_mk {y z : W} (hyR : y ∈ B.orthogonal (lerayRadical L₀ L₁ L₂)) (hy : y ∈ L₁)
    (hz : z ∈ L₀) (hyz : y + z ∈ L₂ ⊔ lerayRadical L₀ L₁ L₂) :
    lerayForm hB hnd h₀ h₁ h₂
        ⟨Submodule.Quotient.mk ⟨y, hyR⟩, mk_mem_symplecticNormalSubmodule hy⟩ =
      ⅟2 * B y z := by
  have hR := lerayRadical_le_orthogonalBilin h₀.ge h₁ h₂.ge
  have hzR := mem_orthogonal_lerayRadical_of_add_mem h₀.ge h₁ h₂.ge hyR hz hyz
  have hT : (lerayGraphMap (isCompl_symplecticNormalSubmodule_lerayRadical hnd h₀ h₁ h₂) _
      ⟨Submodule.Quotient.mk ⟨y, hyR⟩, mk_mem_symplecticNormalSubmodule hy⟩ :
        SymplecticNormal B (lerayRadical L₀ L₁ L₂)) = Submodule.Quotient.mk ⟨z, hzR⟩ := by
    refine lerayGraphMap_eq_of_mem (mk_mem_symplecticNormalSubmodule hz) ?_
    rw [← Submodule.Quotient.mk_add, mk_mem_symplecticNormalSubmodule_iff_of_le hR]
    exact hyz
  rw [lerayForm_eq_lerayGraphForm, lerayGraphForm_apply, hT]
  simp only [IsRefl.symplecticNormalForm_mk]

/-- **Every value of the Leray form is of the form `½ B(y, z)`.** For `y ∈ L₁ ∩ R^⊥`, where `R`
is the Leray radical, there is `z ∈ L₀` with `y + z ∈ L₂ + R`; for any such `z` the Leray form at
the class of `y` is `½ B(y, z)` (`LinearMap.BilinForm.lerayForm_mk`). -/
theorem exists_lerayForm_mk_eq {y : W} (hyR : y ∈ B.orthogonal (lerayRadical L₀ L₁ L₂))
    (hy : y ∈ L₁) :
    ∃ z ∈ L₀, y + z ∈ L₂ ⊔ lerayRadical L₀ L₁ L₂ ∧
        lerayForm hB hnd h₀ h₁ h₂
          ⟨Submodule.Quotient.mk ⟨y, hyR⟩, mk_mem_symplecticNormalSubmodule hy⟩ = ⅟2 * B y z := by
  have hR := lerayRadical_le_orthogonalBilin h₀.ge h₁ h₂.ge
  set h := isCompl_symplecticNormalSubmodule_lerayRadical hnd h₀ h₁ h₂
  set y' : symplecticNormalSubmodule B (lerayRadical L₀ L₁ L₂) L₁ :=
    ⟨Submodule.Quotient.mk ⟨y, hyR⟩, mk_mem_symplecticNormalSubmodule hy⟩
  obtain ⟨z, hz, hzT⟩ := mem_symplecticNormalSubmodule.mp (lerayGraphMap h _ y').property
  have hyz := add_lerayGraphMap_mem h _ y'
  rw [← hzT, ← Submodule.Quotient.mk_add,
    mk_mem_symplecticNormalSubmodule_iff_of_le hR] at hyz
  exact ⟨z, hz, hyz, lerayForm_mk hyR hy hz hyz⟩

/-- **The transverse case.** If `L₀` and `L₂` are complementary, the Leray form at the class of
`y ∈ L₁ ∩ R^⊥` is the Leray graph form of the triple at `y`. For a pairwise transverse triple the
Leray radical `R` is zero (`Submodule.lerayRadical_eq_bot`), so this covers every `y ∈ L₁`. -/
theorem lerayForm_mk_eq_lerayGraphForm (h : IsCompl L₀ L₂) {y : W}
    (hyR : y ∈ B.orthogonal (lerayRadical L₀ L₁ L₂)) (hy : y ∈ L₁) :
    lerayForm hB hnd h₀ h₁ h₂
        ⟨Submodule.Quotient.mk ⟨y, hyR⟩, mk_mem_symplecticNormalSubmodule hy⟩ =
      lerayGraphForm B h L₁ ⟨y, hy⟩ := by
  set z := (lerayGraphMap h L₁ ⟨y, hy⟩ : W)
  have hyz : y + z ∈ L₂ := add_lerayGraphMap_mem h L₁ ⟨y, hy⟩
  rw [lerayGraphForm_apply, lerayForm_mk hyR hy (lerayGraphMap h L₁ ⟨y, hy⟩).property
    (mem_sup_left hyz)]

/-- **The Leray form vanishes when `L₁ ⊆ L₀`.** Then `L₁` lies in the Leray radical, so its image
in the symplectic normal space is zero. -/
theorem lerayForm_eq_zero_of_le (h : L₁ ≤ L₀) : lerayForm hB hnd h₀ h₁ h₂ = 0 := by
  ext ⟨x, hx⟩
  obtain ⟨u, hu, rfl⟩ := mem_symplecticNormalSubmodule.mp hx
  have hu0 : (Submodule.Quotient.mk u : SymplecticNormal B (lerayRadical L₀ L₁ L₂)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    exact inf_le_lerayRadical ⟨h hu, hu⟩
  have hx0 : (⟨Submodule.Quotient.mk u, mk_mem_symplecticNormalSubmodule hu⟩ :
      symplecticNormalSubmodule B (lerayRadical L₀ L₁ L₂) L₁) = 0 := Subtype.ext hu0
  rw [hx0, map_zero, _root_.zero_apply]

/-- **Nondegeneracy of the Leray form.** For a nondegenerate alternating form and Lagrangians
`L₀`, `L₁`, `L₂`, the polar bilinear form of the Leray form is nondegenerate. -/
theorem nondegenerate_polarBilin_lerayForm (hB : LinearMap.IsAlt B) (hnd : B.Nondegenerate)
    (h₀ : B.orthogonal L₀ = L₀) (h₁ : B.orthogonal L₁ = L₁) (h₂ : B.orthogonal L₂ = L₂) :
    (QuadraticMap.polarBilin (lerayForm hB.isRefl hnd h₀ h₁.ge h₂)).Nondegenerate := by
  set R := lerayRadical L₀ L₁ L₂
  -- Permuting the triple does not change its Leray radical, which gives the remaining
  -- transversality of the reduced triple.
  have h₀₁ : IsCompl (symplecticNormalSubmodule B R L₀) (symplecticNormalSubmodule B R L₁) := by
    have := isCompl_symplecticNormalSubmodule_lerayRadical hnd h₀ h₂.ge h₁
    rwa [lerayRadical_swap] at this
  have h₁₂ : IsCompl (symplecticNormalSubmodule B R L₁) (symplecticNormalSubmodule B R L₂) := by
    have := isCompl_symplecticNormalSubmodule_lerayRadical hnd h₁ h₀.ge h₂
    rwa [lerayRadical_swap, lerayRadical_rotate] at this
  rw [lerayForm_eq_lerayGraphForm]
  exact nondegenerate_polarBilin_lerayGraphForm hB.isAlt_symplecticNormalForm
    (hB.isRefl.nondegenerate_symplecticNormalForm hnd)
    (hB.isRefl.symplecticNormalSubmodule_le_orthogonalBilin h₀.ge)
    (hB.isRefl.symplecticNormalSubmodule_le_orthogonalBilin h₁.ge)
    (hB.isRefl.symplecticNormalSubmodule_le_orthogonalBilin h₂.ge) h₀₁.codisjoint h₁₂.disjoint

section Map

variable {W' : Type*} [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
  {B' : BilinForm K W'} (e : B.IsometryEquiv B')

omit [FiniteDimensional K W] [Invertible (2 : K)] [FiniteDimensional K W'] in
/-- An isometry carries the orthogonal of the Leray radical of a triple to the orthogonal of the
Leray radical of the image triple. -/
theorem map_orthogonalBilin_lerayRadical :
    ((lerayRadical L₀ L₁ L₂).orthogonalBilin B).map e.toLinearEquiv.toLinearMap =
      (lerayRadical (L₀.map e.toLinearEquiv.toLinearMap) (L₁.map e.toLinearEquiv.toLinearMap)
        (L₂.map e.toLinearEquiv.toLinearMap)).orthogonalBilin B' := by
  rw [← map_lerayRadical e.toLinearEquiv.injective]
  exact e.toLinearEquiv.map_orthogonalBilin (eQ := LinearMap.id) Function.injective_id
    (fun u v ↦ e.map_app v u) _

omit [FiniteDimensional K W] [Invertible (2 : K)] [FiniteDimensional K W'] in
/-- An isometry carries `R^⊥` for the Leray radical `R` of a triple to `R'^⊥` for the Leray radical
`R'` of the image triple. -/
theorem apply_mem_orthogonal_lerayRadical {y : W}
    (hyR : y ∈ B.orthogonal (lerayRadical L₀ L₁ L₂)) :
    e y ∈ B'.orthogonal (lerayRadical (L₀.map e.toLinearEquiv.toLinearMap)
      (L₁.map e.toLinearEquiv.toLinearMap) (L₂.map e.toLinearEquiv.toLinearMap)) :=
  (map_orthogonalBilin_lerayRadical e).le (mem_map_of_mem hyR)

variable {hB' : LinearMap.IsRefl B'} {hnd' : B'.Nondegenerate}
  {h₀' : B'.orthogonal (L₀.map e.toLinearEquiv.toLinearMap) = L₀.map e.toLinearEquiv.toLinearMap}
  {h₁' : L₁.map e.toLinearEquiv.toLinearMap ≤ B'.orthogonal (L₁.map e.toLinearEquiv.toLinearMap)}
  {h₂' : B'.orthogonal (L₂.map e.toLinearEquiv.toLinearMap) = L₂.map e.toLinearEquiv.toLinearMap}

/-- **Isometry invariance.** An isometry `e` from `B` to `B'` carries the Leray form of
`(L₀, L₁, L₂)` to that of `(e L₀, e L₁, e L₂)`: the value at the class of `e y` is the value at
the class of `y`. -/
theorem lerayForm_map {y : W} (hyR : y ∈ B.orthogonal (lerayRadical L₀ L₁ L₂)) (hy : y ∈ L₁) :
    lerayForm hB' hnd' h₀' h₁' h₂'
        ⟨Submodule.Quotient.mk ⟨e y, apply_mem_orthogonal_lerayRadical e hyR⟩,
          mk_mem_symplecticNormalSubmodule (mem_map_of_mem hy)⟩ =
      lerayForm hB hnd h₀ h₁ h₂
        ⟨Submodule.Quotient.mk ⟨y, hyR⟩, mk_mem_symplecticNormalSubmodule hy⟩ := by
  obtain ⟨z, hz, hyz, hval⟩ :=
    exists_lerayForm_mk_eq (hB := hB) (hnd := hnd) (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hyR hy
  have hyz' : e y + e z ∈ L₂.map e.toLinearEquiv.toLinearMap ⊔
      lerayRadical (L₀.map e.toLinearEquiv.toLinearMap) (L₁.map e.toLinearEquiv.toLinearMap)
        (L₂.map e.toLinearEquiv.toLinearMap) := by
    rw [← map_add, ← map_lerayRadical e.toLinearEquiv.injective, ← Submodule.map_sup]
    exact mem_map_of_mem hyz
  rw [hval, lerayForm_mk (y := e y) (z := e z) _ (mem_map_of_mem hy) (mem_map_of_mem hz) hyz',
    IsometryEquiv.map_app]

variable (hB hnd h₀ h₁ h₂ hB' hnd' h₀' h₁' h₂') in
/-- **Isometry invariance, bundled.** An isometry `e` from `B` to `B'` induces the isometry
`[y] ↦ [e y]` from the Leray form of `(L₀, L₁, L₂)` to that of `(e L₀, e L₁, e L₂)`
(`LinearMap.BilinForm.coe_lerayFormIsometryEquiv_mk`). -/
noncomputable def lerayFormIsometryEquiv :
    (lerayForm hB hnd h₀ h₁ h₂).IsometryEquiv (lerayForm hB' hnd' h₀' h₁' h₂') where
  toLinearEquiv :=
    ((symplecticNormalCongr B B' e.toLinearEquiv (map_lerayRadical e.toLinearEquiv.injective)
      (map_orthogonalBilin_lerayRadical e)).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (map_symplecticNormalSubmodule _ _ _ L₁))
  map_app' x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨u, hu, rfl⟩ := mem_symplecticNormalSubmodule.mp hx
    convert lerayForm_map e u.property hu using 2
    ext
    simp

/-- The isometry `lerayFormIsometryEquiv` sends the class of `y` to the class of `e y`. -/
@[simp]
theorem coe_lerayFormIsometryEquiv_mk {y : W} (hyR : y ∈ B.orthogonal (lerayRadical L₀ L₁ L₂))
    (hy : y ∈ L₁) :
    (lerayFormIsometryEquiv hB hnd h₀ h₁ h₂ e hB' hnd' h₀' h₁' h₂'
        ⟨Submodule.Quotient.mk ⟨y, hyR⟩, mk_mem_symplecticNormalSubmodule hy⟩ :
        SymplecticNormal B' _) =
      Submodule.Quotient.mk ⟨e y, apply_mem_orthogonal_lerayRadical e hyR⟩ := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  simp [lerayFormIsometryEquiv]

end Map

end LinearMap.BilinForm
