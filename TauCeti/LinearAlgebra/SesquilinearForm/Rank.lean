/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Dual.Codimension
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# Dimension of sesquilinear orthogonal complements

A left-separating pairing identifies a subspace of its first argument with a subspace of the
second argument's dual; its orthogonal complement is the coannihilator of that image. For a
reflexive left-separating form on a finite-dimensional space, a subspace is its own double
orthogonal complement (`Submodule.orthogonalBilin_orthogonalBilin_eq`). A left-separating form `B`
induces a left-separating form on the reduction `Aᗮ/A` of a subspace `A`
(`LinearMap.SeparatingLeft.of_orthogonalBilin_reduction`).

Without any finiteness of the ambient spaces, a pairing `B : M₁ →ₗ[K] M₂ →ₗ[K] K` still bounds
the size of orthogonal complements: the orthogonal complement of a finite-dimensional `S ≤ M₁`
has codimension at most `finrank K S` in `M₂`, since `M₂ ⧸ S.orthogonalBilin B` embeds into the
dual of `S`; and if `B` is right-separating, the orthogonal complement of a subspace `S` of
finite codimension has dimension at most that codimension, since it embeds into the dual of
`M₁ ⧸ S`. For the continuous dual pairing these bound the codimension of a preannihilator and the
dimension of an annihilator.
-/

public section

open Module

namespace Submodule

/-- For a left-separating pairing semilinear in its first argument, the dimension of a subspace
and that of its orthogonal complement add up to the dimension of the second space. -/
theorem finrank_add_finrank_orthogonalBilin {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {σ : K ≃+* K} {B : V →ₛₗ[σ.toRingHom] W →ₗ[K] K} (S : Submodule K V)
    (hB : B.SeparatingLeft) : finrank K S + finrank K (S.orthogonalBilin B) = finrank K W := by
  let _ : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  let _ : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  let hp : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
    ⟨RingHom.ext σ.symm_apply_apply, RingHom.ext σ.apply_symm_apply⟩
  let _ : RingHomInvPair σ.symm.toRingHom σ.toRingHom := ⟨hp.comp_eq₂, hp.comp_eq⟩
  let f : S →ₛₗ[σ.toRingHom] Module.Dual K W := B.domRestrict S
  have hrange : LinearMap.range f = S.map B := LinearMap.range_domRestrict _ _
  have hf : Function.Injective f := hB.injective.comp S.subtype_injective
  have hdim : finrank K (S.map B) = finrank K S := by
    rw [← hrange]
    exact (LinearEquiv.ofInjective (σ₂₁ := σ.symm.toRingHom) f hf).finrank_eqₛₗ.symm
  rw [← dualCoannihilator_map_eq_orthogonalBilin (B := B), ← hdim]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq (S.map B)

/-- **The double orthogonal complement.** For a reflexive left-separating form, semilinear in its
first argument, on a finite-dimensional space, a subspace is its own double orthogonal
complement. -/
theorem orthogonalBilin_orthogonalBilin_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {σ : K ≃+* K} {B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K} (S : Submodule K V)
    (hB : B.IsRefl) (hB' : B.SeparatingLeft) :
    (S.orthogonalBilin B).orthogonalBilin B = S := by
  refine (eq_of_le_of_finrank_le (le_orthogonalBilin_orthogonalBilin hB) ?_).symm
  have h₁ := S.finrank_add_finrank_orthogonalBilin hB'
  have h₂ := (S.orthogonalBilin B).finrank_add_finrank_orthogonalBilin hB'
  omega

section Pairing

variable {K M₁ M₂ : Type*} [Field K]
  [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
  (B : M₁ →ₗ[K] M₂ →ₗ[K] K) (S : Submodule K M₁)

/-- The orthogonal complement of a finite-dimensional subspace has finite codimension. -/
instance [FiniteDimensional K S] : FiniteDimensional K (M₂ ⧸ S.orthogonalBilin B) :=
  dualCoannihilator_map_eq_orthogonalBilin (B := B) S ▸
    Subspace.finiteDimensional_quot_dualCoannihilator_iff.mpr inferInstance

/-- The orthogonal complement of a finite-dimensional subspace `S` has codimension at most
`finrank K S`. No finiteness of `M₁` or `M₂` is assumed. -/
theorem finrank_quotient_orthogonalBilin_le [FiniteDimensional K S] :
    finrank K (M₂ ⧸ S.orthogonalBilin B) ≤ finrank K S := by
  rw [← dualCoannihilator_map_eq_orthogonalBilin]
  exact (Subspace.finrank_quotient_dualCoannihilator_eq (S.map B)).le.trans (finrank_map_le B S)

/-- The orthogonal complement of a subspace of dimension at most `n` has codimension at most
`n`. -/
theorem rank_quotient_orthogonalBilin_le_of_le {n : ℕ} (h : Module.rank K S ≤ n) :
    Module.rank K (M₂ ⧸ S.orthogonalBilin B) ≤ n := by
  have := Module.finite_of_rank_le_nat h
  rw [← Module.finrank_eq_rank, Nat.cast_le]
  exact (finrank_quotient_orthogonalBilin_le B S).trans (Module.finrank_le_of_rank_le h)

variable {B}

/-- For a right-separating pairing, the orthogonal complement of a subspace of finite
codimension is finite-dimensional. -/
theorem finiteDimensional_orthogonalBilin (hB : B.SeparatingRight)
    [FiniteDimensional K (M₁ ⧸ S)] : FiniteDimensional K (S.orthogonalBilin B) := by
  have := finite_dualAnnihilator_iff.mpr ‹FiniteDimensional K (M₁ ⧸ S)›
  have : FiniteDimensional K (LinearMap.ker B.flip) := by
    rw [LinearMap.ker_eq_bot.mpr hB.flip_injective]
    infer_instance
  rw [← comap_dualAnnihilator_eq_orthogonalBilin]
  infer_instance

/-- For a right-separating pairing, the orthogonal complement of a subspace `S` of finite
codimension has dimension at most the codimension of `S`. No finiteness of `M₁` or `M₂` is
assumed. -/
theorem finrank_orthogonalBilin_le (hB : B.SeparatingRight) [FiniteDimensional K (M₁ ⧸ S)] :
    finrank K (S.orthogonalBilin B) ≤ finrank K (M₁ ⧸ S) := by
  have := finite_dualAnnihilator_iff.mpr ‹FiniteDimensional K (M₁ ⧸ S)›
  rw [← Subspace.dual_finrank_eq (V := M₁ ⧸ S), S.dualQuotEquivDualAnnihilator.finrank_eq,
    ← comap_dualAnnihilator_eq_orthogonalBilin,
    (equivMapOfInjective B.flip hB.flip_injective _).finrank_eq]
  exact finrank_mono (map_comap_le _ _)

/-- For a right-separating pairing, the orthogonal complement of a subspace of codimension at
most `n` has dimension at most `n`. -/
theorem rank_orthogonalBilin_le_of_le (hB : B.SeparatingRight) {n : ℕ}
    (h : Module.rank K (M₁ ⧸ S) ≤ n) : Module.rank K (S.orthogonalBilin B) ≤ n := by
  have := Module.finite_of_rank_le_nat h
  have := finiteDimensional_orthogonalBilin S hB
  rw [← Module.finrank_eq_rank, Nat.cast_le]
  exact (finrank_orthogonalBilin_le S hB).trans (Module.finrank_le_of_rank_le h)

end Pairing

end Submodule

namespace LinearMap

open Submodule

/-- **The form on an orthogonal reduction is left-separating.** Let `B` be a left-separating form
and `r` a surjection from `Aᗮ` that vanishes on `A ⊓ Aᗮ` and carries `B` to a form `C`. Then `C` is
left-separating: a vector of `Aᗮ` orthogonal to `Aᗮ` lies in `A`. In particular this holds when `r`
realizes the quotient `Aᗮ/A` of an isotropic subspace `A`. -/
theorem SeparatingLeft.of_orthogonalBilin_reduction {K V X : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup X] [Module K X]
    {σ : K ≃+* K} {B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K} {A : Submodule K V}
    {r : A.orthogonalBilin B →ₗ[K] X} {C : X →ₛₗ[σ.toRingHom] X →ₗ[K] K}
    (hB : B.SeparatingLeft) (hr : Function.Surjective r)
    (hker : A.comap (A.orthogonalBilin B).subtype ≤ ker r)
    (hform : ∀ x y : A.orthogonalBilin B, C (r x) (r y) = B x y) : C.SeparatingLeft := by
  intro z hz
  obtain ⟨x, rfl⟩ := hr z
  have hle : A.orthogonalBilin B ≤ (A ⊔ K ∙ (x : V)).orthogonalBilin B := by
    rw [orthogonalBilin_sup]
    refine le_inf le_rfl fun y hy v hv ↦ ?_
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
    rw [map_smulₛₗ, LinearMap.smul_apply, ← hform x ⟨y, hy⟩, hz, smul_zero]
  have h₁ := A.finrank_add_finrank_orthogonalBilin hB
  have h₂ := (A ⊔ K ∙ (x : V)).finrank_add_finrank_orthogonalBilin hB
  have h₃ := finrank_mono hle
  have hx : A = A ⊔ K ∙ (x : V) := eq_of_le_of_finrank_le le_sup_left (by omega)
  exact hker (hx.ge (mem_sup_right (mem_span_singleton_self _)))

end LinearMap
