/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Translations commute with base change

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, and
let `S` be a commutative `R`-algebra. A point `g : H →ₐ[R] R` of `G` has a base change
`AlgHom.pointsBaseChange S g`, the point `s ⊗ h ↦ s * g h` of `G_S = Spec (S ⊗[R] H)`. Right
translation by the base-changed point is the scalar extension of right translation by `g`:

```text
ρ_{g_S} (s ⊗ h) = s ⊗ ρ_g h.
```

The same holds for left translations.

A point is *locally unipotent* when every function is killed by some power of `ρ_g - 1`; when `H`
is a `ℚ`-algebra, these are the points that have a logarithm (`TauCeti.HopfAlgebra.logPoint`). By
the formula above, the base change of a locally unipotent point is locally unipotent, and the
converse holds whenever `h ↦ 1 ⊗ h` is injective: for instance when `S` is faithfully flat over
`R`, or when `H` is flat over `R` and `R → S` is injective, so along every extension of fields.

## Main declarations

* `TauCeti.HopfAlgebra.rightTranslationAlgHom_pointsBaseChange`: right translation by a
  base-changed point is the scalar extension of right translation by the point.
* `WithConv.ofConv_mul_mapValue_apply`: translating by an `S`-valued point `g` is evaluating the
  translate `ρ_g h`, a function on `G_S`.
* `TauCeti.HopfAlgebra.leftTranslationAlgEquiv_pointsBaseChange_tmul`: the same for left
  translation, on pure tensors.
* `WithConv.exists_pow_rightTranslationAlgHom_pointsBaseChange_sub_one_apply_eq_zero`:
  the base change of a locally unipotent point is locally unipotent.
* `WithConv.exists_pow_rightTranslationAlgHom_pointsBaseChange_sub_one_apply_eq_zero_iff`:
  local unipotence of a point is invariant under a scalar extension along which `h ↦ 1 ⊗ h` is
  injective.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 6.7.
-/

public section

open TensorProduct WithConv

namespace TauCeti.HopfAlgebra

section CommSemiring

variable {R H : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [CommSemiring H] [_root_.HopfAlgebra R H]

variable {S} in
/-- Precomposing the scalar extension of an `A`-valued point `x` with right translation by an
`S`-valued point `g` gives the scalar extension of `x g`. -/
theorem baseChangePointsMulEquiv_comp_rightTranslationAlgHom {A : Type*} [CommSemiring A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] (x : WithConv (H →ₐ[R] A))
    (g : WithConv (H →ₐ[R] S)) :
    toConv ((AlgHom.baseChangePointsMulEquiv (K := S) x).ofConv.comp
        (rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S) g))) =
      AlgHom.baseChangePointsMulEquiv (K := S)
        (x * AlgHom.mapValue (IsScalarTower.toAlgHom R S A) g) := by
  rw [comp_rightTranslationAlgHom, map_mul, AlgHom.mapValue_baseChangePointsMulEquiv]
  congr 3

variable {S} in
/-- The value `h(x g)`, for an `A`-valued point `x` and an `S`-valued point `g`, is the value at `x`
of the right translate `ρ_g h`, a function with coefficients in `S`. -/
theorem _root_.WithConv.ofConv_mul_mapValue_apply {A : Type*} [CommSemiring A] [Algebra R A]
    [Algebra S A] [IsScalarTower R S A] (x : WithConv (H →ₐ[R] A)) (g : WithConv (H →ₐ[R] S))
    (h : H) :
    (x * AlgHom.mapValue (IsScalarTower.toAlgHom R S A) g).ofConv h =
      (AlgHom.baseChangePointsMulEquiv (K := S) x).ofConv
        (rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S) g) (1 ⊗ₜ h)) := by
  have := congrArg (fun y : WithConv (S ⊗[R] H →ₐ[S] A) ↦ y.ofConv (1 ⊗ₜ h))
    (baseChangePointsMulEquiv_comp_rightTranslationAlgHom x g)
  simpa only [ofConv_toConv, AlgHom.comp_apply, AlgHom.baseChangePointsMulEquiv_apply_tmul,
    one_smul] using this.symm

/-- **Right translation commutes with base change.** Right translation by the base change of a
point `g` is the scalar extension of right translation by `g`: it sends `s ⊗ h` to
`s ⊗ ρ_g h`. -/
theorem rightTranslationAlgHom_pointsBaseChange (g : WithConv (H →ₐ[R] R)) :
    rightTranslationAlgHom (AlgHom.pointsBaseChange S g) =
      Algebra.TensorProduct.lTensor (S := S) S (rightTranslationAlgHom g) := by
  -- The base-changed point is the scalar extension of the functional `g`.
  have hg : (AlgHom.pointsBaseChange S g).ofConv.toLinearMap =
      Module.Dual.baseChange S g.ofConv.toLinearMap := by
    ext h
    simp [Algebra.algebraMap_eq_smul_one]
  refine Algebra.TensorProduct.ext' fun s h ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    rightTranslationAlgHom_apply_eq_tensorComponent,
    rightTranslationAlgHom_apply_eq_tensorComponent, hg, TauCeti.Coalgebra.baseChange_comul_tmul,
    LinearMap.tensorComponent_distribBaseChange]

/-- Right translation by the base change of a point `g` sends `s ⊗ h` to `s ⊗ ρ_g h`. -/
@[simp]
theorem rightTranslationAlgHom_pointsBaseChange_tmul (g : WithConv (H →ₐ[R] R)) (s : S) (h : H) :
    rightTranslationAlgHom (AlgHom.pointsBaseChange S g) (s ⊗ₜ[R] h) =
      s ⊗ₜ[R] rightTranslationAlgHom g h := by
  rw [rightTranslationAlgHom_pointsBaseChange, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
    id_eq]

/-- Left translation by the base change of a point `g` sends `s ⊗ h` to `s ⊗ λ_g h`, where `λ_g` is
left translation by `g`. -/
@[simp]
theorem leftTranslationAlgEquiv_pointsBaseChange_tmul (g : WithConv (H →ₐ[R] R)) (s : S) (h : H) :
    leftTranslationAlgEquiv (AlgHom.pointsBaseChange S g) (s ⊗ₜ[R] h) =
      s ⊗ₜ[R] leftTranslationAlgEquiv g h := by
  rw [leftTranslationAlgEquiv_apply, leftTranslationAlgEquiv_apply, TensorProduct.comul_tmul]
  induction Coalgebra.comul (R := R) h with
  | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | tmul y z => simp

end CommSemiring

section CommRing

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H]
  [_root_.HopfAlgebra R H] (g : WithConv (H →ₐ[R] R))

/-- **Base change preserves locally unipotent points.** If right translation by a point `g` is
locally unipotent, so is right translation by the base change of `g`. -/
theorem _root_.WithConv.exists_pow_rightTranslationAlgHom_pointsBaseChange_sub_one_apply_eq_zero
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0)
    (z : S ⊗[R] H) :
    ∃ n : ℕ,
      (((rightTranslationAlgHom (AlgHom.pointsBaseChange S g)).toLinearMap - 1) ^ n) z = 0 := by
  -- Over `R`, translation by the base-changed point is `1 ⊗ ρ_g`.
  have hsemi : Function.Semiconj (AddMonoidHom.id (S ⊗[R] H))
      ((rightTranslationAlgHom g).toLinearMap.lTensor S)
      (rightTranslationAlgHom (AlgHom.pointsBaseChange S g)).toLinearMap := fun y ↦ by
    rw [AddMonoidHom.id_apply, AddMonoidHom.id_apply, AlgHom.toLinearMap_apply,
      rightTranslationAlgHom_pointsBaseChange, AlgHom.coe_tensorProduct_map_id,
      LinearMap.baseChange_eq_lTensor]
  obtain ⟨n, hn⟩ := LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero S hg z
  exact ⟨n, by rw [← AddMonoidHom.id_apply _ z, ← Module.End.map_pow_sub_one_apply _ hsemi, hn,
    map_zero]⟩

/-- **Local unipotence of a point is invariant under scalar extension** along which
`h ↦ 1 ⊗ h` is injective: for instance when `S` is faithfully flat over `R`, or when `H` is flat
over `R` and `R → S` is injective, so along every extension of fields. -/
theorem _root_.WithConv.exists_pow_rightTranslationAlgHom_pointsBaseChange_sub_one_apply_eq_zero_iff
    (hinj : Function.Injective (TensorProduct.mk R S H 1)) :
    (∀ z : S ⊗[R] H, ∃ n : ℕ,
        (((rightTranslationAlgHom (AlgHom.pointsBaseChange S g)).toLinearMap - 1) ^ n) z = 0) ↔
      ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0 := by
  refine ⟨fun hgS x ↦ ?_,
    g.exists_pow_rightTranslationAlgHom_pointsBaseChange_sub_one_apply_eq_zero⟩
  have hsemi : Function.Semiconj (TensorProduct.mk R S H 1)
      (rightTranslationAlgHom g).toLinearMap
      (rightTranslationAlgHom (AlgHom.pointsBaseChange S g)).toLinearMap := fun h ↦ by simp
  obtain ⟨n, hn⟩ := hgS (TensorProduct.mk R S H 1 x)
  exact ⟨n, hinj (by rw [Module.End.map_pow_sub_one_apply _ hsemi, hn, map_zero])⟩

end CommRing

end TauCeti.HopfAlgebra
