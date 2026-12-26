/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The kernel of a symmetric power

Over a field, an endomorphism inducing the identity on the positive-degree symmetric
power is scalar, with scalar a root of unity of order dividing the degree.
This identifies the ambiguity in recovering an operator from its symmetric square even
in characteristic two. Testing pure powers against linear forms avoids division
by the factorial of the degree.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

/-- The degree of homogeneity of a symmetric power is the number of factors. -/
@[simp]
theorem map_smul {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Fintype ι] (a : R) (f : M →ₗ[R] N) :
    map (ι := ι) (a • f) = a ^ Fintype.card ι • map f := by
  refine SymmetricPower.ext fun m ↦ ?_
  simpa only [map_tprod, LinearMap.smul_apply, RingHom.id_apply, Finset.prod_const,
    Finset.card_univ] using
    (tprod R).map_smul_univ (fun _ : ι ↦ a) (fun i ↦ f (m i))

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

private theorem pow_apply_eq_of_map_eq_one {f : Module.End K V}
    (h : map (ι := Fin d) f = 1) (v : V) (ℓ : Module.Dual K V) :
    ℓ (f v) ^ d = ℓ v ^ d := by
  have he := LinearMap.congr_fun h (⨂ₛ[K] (_ : Fin d), v)
  rw [map_tprod, one_apply_eq_self] at he
  simpa using congrArg (fun x ↦ SymmetricAlgebra.lift ℓ (toSymmetricAlgebra K V d x)) he

/-- The kernel of the degree-`d` symmetric power consists precisely of scalar operators
whose scalar is a `d`-th root of unity. -/
theorem map_eq_one_iff (hd : d ≠ 0) {f : Module.End K V} :
    map (ι := Fin d) f = 1 ↔ ∃ a : K, a ^ d = 1 ∧ f = a • 1 := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨1, one_pow _, Subsingleton.elim _ _⟩
    obtain ⟨a, rfl⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := f) fun v hv ↦ by
        have hout : f v ∉ Submodule.span K {v} := by
          simpa using hv.notMem_span_image (show (1 : Fin 2) ∉ {0} by decide)
        obtain ⟨ℓ, hne, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hout inferInstance
        have he := pow_apply_eq_of_map_eq_one h v ℓ
        rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_eq_bot] at hzero
        exact pow_ne_zero d hne (he.trans (by rw [hzero, zero_pow hd]))
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K hv
    exact ⟨a, by simpa [hℓ] using pow_apply_eq_of_map_eq_one h v ℓ, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    simp [ha, Module.End.one_eq_id]

/-- An invertible operator is determined by its positive symmetric power up to
multiplication by a root of unity. -/
theorem map_eq_map_iff (hd : d ≠ 0) {f : Module.End K V} (g : (Module.End K V)ˣ) :
    map (ι := Fin d) f = map (g : Module.End K V) ↔
      ∃ a : K, a ^ d = 1 ∧ f = a • (g : Module.End K V) := by
  constructor
  · intro h
    have he : map (ι := Fin d) (f * (↑g⁻¹ : Module.End K V)) = 1 := by
      rw [Module.End.mul_eq_comp, map_comp, h, ← map_comp, ← Module.End.mul_eq_comp, Units.mul_inv]
      simp [Module.End.one_eq_id, map_id]
    obtain ⟨a, ha, heq⟩ := (map_eq_one_iff hd).mp he
    refine ⟨a, ha, ?_⟩
    simpa only [mul_assoc, Units.inv_mul, mul_one, smul_mul_assoc, one_mul] using
      congrArg (· * (g : Module.End K V)) heq
  · rintro ⟨a, ha, rfl⟩
    rw [map_smul, Fintype.card_fin, ha, one_smul]

end SymmetricPower
