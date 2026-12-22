/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Idempotent
public import TauCeti.Algebra.Octonion.Representation
public import TauCeti.RepresentationTheory.InvariantForm.Invariants

/-!
# Homomorphisms into `Aut(𝕆)` with a fixed imaginary octonion

Let `ρ : Γ → Aut(𝕆)` be a homomorphism from a group into the automorphism group of the split
octonions `𝕆 = TauCeti.Octonion K` over an algebraically closed field `K` in which `2 ≠ 0`, so that
`Aut(𝕆)` is the group `G₂(K)` and the representation `TauCeti.Octonion.imaginaryRep ρ` on the
imaginary octonions is its seven-dimensional representation `v` composed with `ρ`. This file shows
that when `v ∘ ρ` is semisimple, `ρ` is conjugate into the long-root `SL₃`
(`TauCeti.Octonion.specialLinearAut`) exactly when `v ∘ ρ` has a nonzero fixed vector
(`TauCeti.Octonion.exists_conj_eq_specialLinearAut_iff_invariants_imaginaryRep_ne_bot`).

The long-root `SL₃` fixes the imaginary octonion `⟨1, -1, 0, 0⟩`, so the image of a homomorphism
conjugate into it fixes a conjugate of that octonion. Conversely:

* Automorphisms preserve the polar form of the norm, so `v ∘ ρ` preserves its restriction to the
  imaginary octonions (`TauCeti.Octonion.isInvariantForm_imaginaryRep_polarBilin_restrict`), which
  is nondegenerate when `2` is invertible
  (`TauCeti.Octonion.separatingLeft_polarBilin_restrict_imaginary`).
* For a semisimple representation the fixed vectors of an invariant nondegenerate form span a
  nondegenerate subspace
  (`TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_invariants`), so the norm
  cannot vanish on all of them
  (`TauCeti.Representation.IsInvariantForm.exists_mem_invariants_ne_zero`): a nonzero fixed
  imaginary octonion gives a fixed imaginary octonion of nonzero norm
  (`TauCeti.Octonion.exists_mem_invariants_imaginaryRep_norm_ne_zero`). Without semisimplicity the
  fixed vectors may all be isotropic, as for a regular unipotent element of `G₂(ℂ)`, whose fixed
  imaginary octonions form an isotropic line.
* The stabilizer of an imaginary octonion of nonzero norm is a conjugate of the long-root `SL₃`
  (`TauCeti.Octonion.exists_stabilizer_eq_map_range_specialLinearAut_of_norm_ne_zero`), and
  `TauCeti.Octonion.specialLinearAut` is injective, so `ρ` is the conjugate of a homomorphism
  into `SL₃(K)` (`TauCeti.Octonion.exists_conj_eq_specialLinearAut_of_forall_map_eq_self`).

Read over `ℂ` for a discrete parameter `φ` of `G₂`, so that `v ∘ φ` is completely reducible, this
is the dual-group step behind the pole criterion of Gan and Savin: for such `φ` a pole of
`L(s, v ∘ φ)` at `s = 0` is a nonzero fixed vector of `v ∘ φ`, and this file puts `φ` inside a
conjugate of the long-root `SL₃`. Identifying `TauCeti.Octonion.specialLinearAut` with the
embedding `j` of Gan and Savin is not done here. It is also the
first reduction in Griess's conjugacy theorem: if `v ∘ ρ ≅ v ∘ ρ'` are semisimple and have a
nonzero fixed vector, then `ρ` and `ρ'` are both conjugate into the long-root `SL₃`.

## Main results

* `TauCeti.Octonion.exists_mem_invariants_imaginaryRep_norm_ne_zero`: a semisimple `v ∘ ρ` with a
  nonzero fixed vector fixes an imaginary octonion of nonzero norm.
* `TauCeti.Octonion.exists_conj_eq_specialLinearAut_of_forall_map_eq_self`: a homomorphism fixing
  an imaginary octonion of nonzero norm is conjugate into the long-root `SL₃`.
* `TauCeti.Octonion.invariants_imaginaryRep_ne_bot_of_conj_eq_specialLinearAut`: a homomorphism
  conjugate into the long-root `SL₃` has a nonzero fixed imaginary octonion.
* `TauCeti.Octonion.exists_conj_eq_specialLinearAut_iff_invariants_imaginaryRep_ne_bot`: for
  semisimple `v ∘ ρ`, the two conditions are equivalent.

## References

* W. T. Gan and G. Savin, *The local Langlands conjecture for G₂*, Forum Math. Pi 11 (2023), e28,
  Lemma 2.4(i) and its proof, for the pole criterion on parameters.
* R. L. Griess, Jr., *Basic conjugacy theorems for G₂*, Invent. Math. 121 (1995), 257–277,
  Theorem 1.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix

variable {K : Type*} [Field K] {Γ : Type*}

/-! ### Fixed imaginary octonions of nonzero norm -/

/-- **A semisimple `v ∘ ρ` with a nonzero fixed vector fixes an imaginary octonion of nonzero
norm**, over a field in which `2 ≠ 0`. -/
theorem exists_mem_invariants_imaginaryRep_norm_ne_zero [NeZero (2 : K)] [Group Γ]
    {ρ : Γ →* automorphismGroup K (Octonion K)} [(imaginaryRep ρ).IsSemisimpleRepresentation]
    (h : (imaginaryRep ρ).invariants ≠ ⊥) :
    ∃ x ∈ (imaginaryRep ρ).invariants, norm (x : Octonion K) ≠ 0 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  -- The norm on the imaginary octonions has the restricted polar form.
  have hB : ((normQuadraticForm K).comp (imaginary K).subtype).polarBilin =
      LinearMap.BilinForm.restrict (QuadraticMap.polarBilin (normQuadraticForm K))
        (imaginary K) :=
    LinearMap.ext₂ fun x y ↦ by simp [QuadraticMap.polar]
  have hρ := isInvariantForm_imaginaryRep_polarBilin_restrict ρ
  have hsep := separatingLeft_polarBilin_restrict_imaginary (R := K)
  rw [← hB] at hρ hsep
  obtain ⟨x, hx, hx0⟩ := hρ.exists_mem_invariants_ne_zero hsep h
  exact ⟨x, hx, by simpa using hx0⟩

/-! ### Conjugation into the long-root `SL₃` -/

/-- **A homomorphism fixing an imaginary octonion of nonzero norm is conjugate into the long-root
`SL₃`**, over an algebraically closed field in which `2 ≠ 0`: it is the conjugate of a homomorphism
into `SL₃(K)`, composed with `TauCeti.Octonion.specialLinearAut`. -/
theorem exists_conj_eq_specialLinearAut_of_forall_map_eq_self [IsAlgClosed K] [NeZero (2 : K)]
    [Monoid Γ] {ρ : Γ →* automorphismGroup K (Octonion K)} {x : Octonion K}
    (hx : x ∈ imaginary K) (h0 : norm x ≠ 0)
    (hρ : ∀ γ, ((ρ γ : automorphismGroup K (Octonion K)) : Octonion K ≃ₗ[K] Octonion K) x = x) :
    ∃ (g : automorphismGroup K (Octonion K)) (τ : Γ →* SpecialLinearGroup (Fin 3) K),
      ∀ γ, MulAut.conj g (ρ γ) = specialLinearAut (τ γ) := by
  obtain ⟨g, hg⟩ := exists_stabilizer_eq_map_range_specialLinearAut_of_norm_ne_zero hx h0
  set ψ := (MulAut.conj g⁻¹).toMonoidHom.comp ρ
  have hmem (γ : Γ) : ψ γ ∈ (specialLinearAut (R := K)).range := by
    have hs : ρ γ ∈ MulAction.stabilizer (automorphismGroup K (Octonion K)) x := by
      rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, LinearEquiv.smul_def]
      exact hρ γ
    rw [hg] at hs
    obtain ⟨_, ⟨A, rfl⟩, hA⟩ := Subgroup.mem_map.1 hs
    exact ⟨A, by simp [ψ, ← hA, MulAut.conj_apply, mul_assoc]⟩
  refine ⟨g⁻¹, (MonoidHom.ofInjective specialLinearAut_injective).symm.toMonoidHom.comp
    (ψ.codRestrict _ hmem), fun γ => ?_⟩
  simp [ψ, MonoidHom.apply_ofInjective_symm]

/-- **A homomorphism conjugate into the long-root `SL₃` has a nonzero fixed imaginary octonion**:
the conjugate of `⟨1, -1, 0, 0⟩`, which the long-root `SL₃` fixes. -/
theorem invariants_imaginaryRep_ne_bot_of_conj_eq_specialLinearAut {R : Type*} [CommRing R]
    [Nontrivial R] [Group Γ] {ρ : Γ →* automorphismGroup R (Octonion R)}
    {g : automorphismGroup R (Octonion R)} {τ : Γ →* SpecialLinearGroup (Fin 3) R}
    (h : ∀ γ, MulAut.conj g (ρ γ) = specialLinearAut (τ γ)) :
    (imaginaryRep ρ).invariants ≠ ⊥ := by
  set e : Octonion R := ⟨1, -1, 0, 0⟩
  have he : e ∈ imaginary R := by simp [e]
  have he0 : e ≠ 0 := fun h0 => one_ne_zero (congrArg Octonion.a h0)
  -- The conjugate `g⁻¹ e` is a nonzero fixed imaginary octonion.
  set z : imaginary R :=
    ⟨((g⁻¹ : automorphismGroup R (Octonion R)) : Octonion R ≃ₗ[R] Octonion R) e,
      (map_mem_imaginary_iff_of_mem_automorphismGroup (g⁻¹).property).2 he⟩
  have hz : z ∈ (imaginaryRep ρ).invariants := fun γ => by
    have hρ : ρ γ = g⁻¹ * specialLinearAut (τ γ) * g := by
      rw [← h γ, MulAut.conj_apply]
      group
    have hτ : ((specialLinearAut (τ γ) : automorphismGroup R (Octonion R)) :
        Octonion R ≃ₗ[R] Octonion R) e = e := by
      ext <;> simp [e]
    refine Subtype.ext ?_
    rw [coe_imaginaryRep_apply, hρ]
    simp [z, Subgroup.coe_mul, hτ]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hz
  exact he0 ((LinearEquiv.map_eq_zero_iff _).1 (congrArg Subtype.val hz))

/-- **A homomorphism into `Aut(𝕆)` with semisimple `v ∘ ρ` is conjugate into the long-root `SL₃`
exactly when `v ∘ ρ` has a nonzero fixed vector**, over an algebraically closed field in which
`2 ≠ 0`. -/
theorem exists_conj_eq_specialLinearAut_iff_invariants_imaginaryRep_ne_bot [IsAlgClosed K]
    [NeZero (2 : K)] [Group Γ] {ρ : Γ →* automorphismGroup K (Octonion K)}
    [(imaginaryRep ρ).IsSemisimpleRepresentation] :
    (∃ (g : automorphismGroup K (Octonion K)) (τ : Γ →* SpecialLinearGroup (Fin 3) K),
      ∀ γ, MulAut.conj g (ρ γ) = specialLinearAut (τ γ)) ↔ (imaginaryRep ρ).invariants ≠ ⊥ := by
  refine ⟨fun ⟨_, _, h⟩ => invariants_imaginaryRep_ne_bot_of_conj_eq_specialLinearAut h,
    fun h => ?_⟩
  obtain ⟨x, hx, h0⟩ := exists_mem_invariants_imaginaryRep_norm_ne_zero h
  exact exists_conj_eq_specialLinearAut_of_forall_map_eq_self x.property h0 fun γ => by
    simpa using congrArg Subtype.val (hx γ)

end Octonion

end TauCeti
