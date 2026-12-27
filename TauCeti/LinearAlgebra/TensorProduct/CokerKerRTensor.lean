/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The cokernel of an isogeny as the kernel of its tensor product

Let `A → B → D → 0` be an exact sequence of modules with `A → B` injective, and let `φ : X → Y` be a
linear map to a flat module such that `φ ⊗ B` is bijective. The snake lemma then identifies the
cokernel of `φ ⊗ A` with the kernel of `φ ⊗ D`. For `A = R` this is the cokernel of `φ`.

For `ℤ → ℚ → ℚ/ℤ` this is the isomorphism `Y / φ X ≃ ker (φ ⊗ ℚ/ℤ)` of an isogeny of lattices. For
the Deligne module `(T, F)` of an abelian variety over a finite field and `φ = F - 1`, it identifies
`T / (F - 1) T` with the kernel of `F - 1` on `T ⊗ ℚ/ℤ`.

## Main definitions

* `LinearMap.cokerRTensorEquivKerRTensor`: the isomorphism
  `(Y ⊗ A) ⧸ range (φ ⊗ A) ≃ₗ[R] ker (φ ⊗ D)`, under the hypotheses above.
* `LinearMap.cokerEquivKerRTensor`: the isomorphism `Y ⧸ range φ ≃ₗ[R] ker (φ ⊗ D)`, for `A = R`.
* `LinearMap.cokerEquivKerRTensorAddCircle`: the case `ℤ → 𝕜 → AddCircle p`, for an element `p` of
  infinite order in an abelian group `𝕜`, a flat abelian group `Y` and `φ` with `φ ⊗ 𝕜` bijective;
  for instance `AddCircle (1 : ℚ) = ℚ/ℤ`.

## References

* P. Deligne, *Variétés abéliennes ordinaires sur un corps fini*, Invent. Math. **8** (1969),
  238–243.
-/

public section

namespace LinearMap

open Function TensorProduct

section General

variable {R X Y A B D : Type*} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Module.Flat R Y] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
  (φ : X →ₗ[R] Y) {q : B →ₗ[R] D}

section Cokernel

variable {i : A →ₗ[R] B} (hφ : Bijective (φ.rTensor B)) (hi : Injective i) (hiq : Exact i q)
  (hq : Surjective q)

/-- Let `A → B → D → 0` be exact with `i : A → B` injective, and let `φ : X → Y` be a linear map to
a flat module such that `φ ⊗ B` is bijective. The inverse of the connecting map of the snake lemma
is an isomorphism from the cokernel of `φ ⊗ A` to the kernel of `φ ⊗ D`. -/
noncomputable def cokerRTensorEquivKerRTensor :
    ((Y ⊗[R] A) ⧸ range (φ.rTensor A)) ≃ₗ[R] ker (φ.rTensor D) :=
  have hX := lTensor_exact X hiq hq
  have hY := lTensor_exact Y hiq hq
  have hX₂ := lTensor_surjective X hq
  have hY₁ := Module.Flat.lTensor_preserves_injective_linearMap (M := Y) i hi
  have h₁ : i.lTensor Y ∘ₗ φ.rTensor A = φ.rTensor B ∘ₗ i.lTensor X := by
    rw [lTensor_comp_rTensor, rTensor_comp_lTensor]
  have h₂ : q.lTensor Y ∘ₗ φ.rTensor B = φ.rTensor D ∘ₗ q.lTensor X := by
    rw [lTensor_comp_rTensor, rTensor_comp_lTensor]
  have hδ : Bijective (hX.snakeδ hY hX₂ hY₁ h₁ h₂) :=
    ⟨hX.snakeδ_injective hY hX₂ hY₁ h₁ h₂ hφ.1, hX.snakeδ_surjective hY hX₂ hY₁ h₁ h₂ hφ.2⟩
  (LinearEquiv.ofBijective _ hδ).symm

/-- The inverse of `cokerRTensorEquivKerRTensor` sends the image of `z : X ⊗ B` to the class of `w`,
where `w : Y ⊗ A` and `z` have the same image in `Y ⊗ B`. -/
theorem cokerRTensorEquivKerRTensor_symm_apply {w : Y ⊗[R] A} {z : X ⊗[R] B}
    (hz : φ.rTensor B z = i.lTensor Y w) (h : q.lTensor X z ∈ ker (φ.rTensor D)) :
    (φ.cokerRTensorEquivKerRTensor hφ hi hiq hq).symm ⟨q.lTensor X z, h⟩ =
      Submodule.Quotient.mk w := by
  rw [cokerRTensorEquivKerRTensor, LinearEquiv.symm_symm]
  exact (LinearEquiv.ofBijective_apply _ _).trans
    ((lTensor_exact X hiq hq).snakeδ_apply _ _ _ _ _ _ z rfl w hz.symm)

/-- The isomorphism `cokerRTensorEquivKerRTensor` sends the class of `w : Y ⊗ A` to the image of
`z : X ⊗ B`, where `w` and `z` have the same image in `Y ⊗ B`. -/
theorem cokerRTensorEquivKerRTensor_apply_mk {w : Y ⊗[R] A} {z : X ⊗[R] B}
    (hz : φ.rTensor B z = i.lTensor Y w) :
    (φ.cokerRTensorEquivKerRTensor hφ hi hiq hq (Submodule.Quotient.mk w) : X ⊗[R] D) =
      q.lTensor X z := by
  have h : q.lTensor X z ∈ ker (φ.rTensor D) := by
    have hc : φ.rTensor D ∘ₗ q.lTensor X = q.lTensor Y ∘ₗ φ.rTensor B := by
      rw [rTensor_comp_lTensor, lTensor_comp_rTensor]
    refine (LinearMap.congr_fun hc z).trans ?_
    rw [LinearMap.comp_apply, hz, (lTensor_exact Y hiq hq).apply_apply_eq_zero]
  rw [← φ.cokerRTensorEquivKerRTensor_symm_apply hφ hi hiq hq hz h, LinearEquiv.apply_symm_apply]

end Cokernel

variable {i : R →ₗ[R] B} (hφ : Bijective (φ.rTensor B)) (hi : Injective i) (hiq : Exact i q)
  (hq : Surjective q)

/-- Let `R → B → D → 0` be exact with `i : R → B` injective, and let `φ : X → Y` be a linear map to
a flat module such that `φ ⊗ B` is bijective. Then the cokernel of `φ` is isomorphic to the kernel
of `φ ⊗ D`. -/
noncomputable def cokerEquivKerRTensor : (Y ⧸ range φ) ≃ₗ[R] ker (φ.rTensor D) :=
  (cokerEquivOfComp (TensorProduct.rid R X).symm (TensorProduct.rid R Y).symm
    (by ext x; simp)).trans (φ.cokerRTensorEquivKerRTensor hφ hi hiq hq)

/-- The isomorphism `cokerEquivKerRTensor` sends the class of `y` to the image of `z : X ⊗ B`, where
`φ ⊗ B` sends `z` to `y ⊗ i 1`. -/
theorem cokerEquivKerRTensor_apply_mk {y : Y} {z : X ⊗[R] B} (hz : φ.rTensor B z = y ⊗ₜ i 1) :
    (φ.cokerEquivKerRTensor hφ hi hiq hq (Submodule.Quotient.mk y) : X ⊗[R] D) =
      q.lTensor X z := by
  rw [cokerEquivKerRTensor, LinearEquiv.trans_apply, cokerEquivOfComp_mk, rid_symm_apply]
  exact φ.cokerRTensorEquivKerRTensor_apply_mk hφ hi hiq hq (hz.trans (lTensor_tmul ..).symm)

/-- The inverse of `cokerEquivKerRTensor` sends the image of `z : X ⊗ B` to the class of `y`, where
`φ ⊗ B` sends `z` to `y ⊗ i 1`. -/
theorem cokerEquivKerRTensor_symm_apply {y : Y} {z : X ⊗[R] B} (hz : φ.rTensor B z = y ⊗ₜ i 1)
    (h : q.lTensor X z ∈ ker (φ.rTensor D)) :
    (φ.cokerEquivKerRTensor hφ hi hiq hq).symm ⟨q.lTensor X z, h⟩ = Submodule.Quotient.mk y := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (φ.cokerEquivKerRTensor_apply_mk hφ hi hiq hq hz).symm

end General

section AddCircle

variable {X Y 𝕜 : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Flat ℤ Y] [AddCommGroup 𝕜]
  (φ : X →ₗ[ℤ] Y) {p : 𝕜} (hp : ¬IsOfFinAddOrder p) (hφ : Bijective (φ.rTensor 𝕜))

/-- The map `n ↦ n • p` is injective if `p` has infinite order. -/
private theorem injective_toSpanSingleton_int {p : 𝕜} (hp : ¬IsOfFinAddOrder p) :
    Injective (toSpanSingleton ℤ 𝕜 p) := fun a b h ↦ by
  rw [toSpanSingleton_apply, toSpanSingleton_apply] at h
  exact injective_zsmul_iff_not_isOfFinAddOrder.2 hp h

/-- The sequence `ℤ → 𝕜 → AddCircle p` with first map `n ↦ n • p` is exact. -/
private theorem exact_toSpanSingleton_mk' (p : 𝕜) :
    Exact (toSpanSingleton ℤ 𝕜 p)
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)).toIntLinearMap := fun a ↦ by
  rw [AddMonoidHom.coe_toIntLinearMap, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff, Set.mem_range]
  simp only [toSpanSingleton_apply]

/-- Let `p` be an element of infinite order in an abelian group `𝕜`, and let `φ : X → Y` be a
homomorphism to a flat abelian group such that `φ ⊗ 𝕜` is bijective. Then the cokernel of `φ` is
isomorphic to the kernel of `φ ⊗ AddCircle p`. For `p = 1` in `ℚ` the coefficients are `ℚ/ℤ`. -/
noncomputable def cokerEquivKerRTensorAddCircle :
    (Y ⧸ range φ) ≃ₗ[ℤ] ker (φ.rTensor (AddCircle p)) :=
  φ.cokerEquivKerRTensor hφ
    (injective_toSpanSingleton_int hp) (exact_toSpanSingleton_mk' p)
    (by rw [AddMonoidHom.coe_toIntLinearMap]; exact QuotientAddGroup.mk'_surjective _)

/-- If `φ x = n • y` and `n • b = p`, then the isomorphism `cokerEquivKerRTensorAddCircle` sends the
class of `y` to `x ⊗ b`. For a map `ψ : Y → X` such that `φ ∘ ψ` is multiplication by `n ≠ 0`, and
for `p` in a field of characteristic zero, this is the formula `y ↦ ψ y ⊗ p / n`. -/
theorem cokerEquivKerRTensorAddCircle_apply_mk {x : X} {y : Y} {b : 𝕜} {n : ℤ}
    (hx : φ x = n • y) (hb : n • b = p) :
    (φ.cokerEquivKerRTensorAddCircle hp hφ (Submodule.Quotient.mk y) : X ⊗[ℤ] AddCircle p) =
      x ⊗ₜ[ℤ] (b : AddCircle p) := by
  have hz : φ.rTensor 𝕜 (x ⊗ₜ b) = y ⊗ₜ toSpanSingleton ℤ 𝕜 p 1 := by
    rw [rTensor_tmul, hx, smul_tmul, hb, toSpanSingleton_apply_one]
  rw [cokerEquivKerRTensorAddCircle, φ.cokerEquivKerRTensor_apply_mk hφ _ _ _ hz, lTensor_tmul,
    AddMonoidHom.coe_toIntLinearMap, QuotientAddGroup.mk'_apply]

/-- If `φ x = n • y` and `n • b = p`, then the inverse of `cokerEquivKerRTensorAddCircle` sends
`x ⊗ b` to the class of `y`. -/
theorem cokerEquivKerRTensorAddCircle_symm_apply_tmul {x : X} {y : Y} {b : 𝕜} {n : ℤ}
    (hx : φ x = n • y) (hb : n • b = p)
    (h : x ⊗ₜ[ℤ] (b : AddCircle p) ∈ ker (φ.rTensor (AddCircle p))) :
    (φ.cokerEquivKerRTensorAddCircle hp hφ).symm ⟨x ⊗ₜ[ℤ] (b : AddCircle p), h⟩ =
      Submodule.Quotient.mk y := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (φ.cokerEquivKerRTensorAddCircle_apply_mk hp hφ hx hb).symm

end AddCircle

end LinearMap
