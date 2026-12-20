/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.CategoryO
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.CharacterRing
public import TauCeti.LinearAlgebra.Exact

/-!
# Formal characters of Kac–Moody modules

For a module in Kac's category `O`, its formal character is the integer-valued Hahn series
whose coefficient at a weight is the dimension of that weight space. The finite family of
upper bounds in the definition of `O` ensures that this series belongs to the character ring.
Weights are functionals on the full Cartan space, so central and degree coordinates are retained.

Characters are invariant under module isomorphisms and additive on short exact sequences.
In particular, the character of a module is the sum of the characters of a submodule and its
quotient. These statements use finite-dimensional weight spaces, without requiring the whole
module to be finite-dimensional.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§9.1 and 9.7.
-/

public section

open Module TauCeti.ConeExponent

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [CharZero K] [Finite I]
  [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (PresentedLieAlgebra R) M] [LieModule K (PresentedLieAlgebra R) M]

/-- The formal character of an object of Kac's category `O`, with integer coefficients. -/
noncomputable def formalCharacter (hM : IsCategoryO R M) : R.CharacterRing ℤ := by
  classical
  have hS := hM.exists_finite_forall_rootLE.choose_spec.1
  have hb := hM.exists_finite_forall_rootLE.choose_spec.2
  exact HahnSeries.ofConeBounded (hC := R.isPointed_posRootCone)
    (fun μ => (finrank K (weightSpace R M μ) : ℤ)) hS.toFinset (by
      intro μ hμ
      obtain ⟨lam, hlam, hle⟩ := hb μ (by
        intro hbot
        rw [hbot] at hμ
        simp at hμ)
      exact ⟨lam, hS.mem_toFinset.mpr hlam,
        (Submodule.mem_toAddSubmonoid _ _).mpr (CartanRealization.rootLE_iff.mp hle)⟩)

/-- The coefficient of a formal character is the weight multiplicity. -/
@[simp]
theorem coeff_formalCharacter (hM : IsCategoryO R M) (μ : Dual K H) :
    (formalCharacter hM).coeff (toConeExponent μ) =
      (finrank K (weightSpace R M μ) : ℤ) := by
  simp [formalCharacter]

/-- The support of the character is exactly the set of nonzero weight spaces. -/
theorem mem_support_formalCharacter (hM : IsCategoryO R M) (μ : Dual K H) :
    toConeExponent μ ∈ (formalCharacter hM).support ↔ weightSpace R M μ ≠ ⊥ := by
  let := hM.finiteDimensional_weightSpace μ
  simp [HahnSeries.mem_support, Submodule.finrank_eq_zero]

variable {N P : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]
  [AddCommGroup P] [Module K P]
  [LieRingModule (PresentedLieAlgebra R) P] [LieModule K (PresentedLieAlgebra R) P]

/-- Isomorphic modules in `O` have equal formal characters. -/
theorem _root_.LieModuleEquiv.formalCharacter_eq
    (e : M ≃ₗ⁅K,PresentedLieAlgebra R⁆ N) (hM : IsCategoryO R M) (hN : IsCategoryO R N) :
    formalCharacter hM = formalCharacter hN := by
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = μ
  simp only [coeff_formalCharacter]
  congr 1
  exact (e.toLinearEquiv.ofSubmodules (weightSpace R M μ) (weightSpace R N μ)
    (e.toLieModuleHom.map_kacMoodyWeightSpace_of_surjective e.surjective
      hM.iSup_weightSpace_eq_top μ)).finrank_eq

/-- Formal characters are additive on short exact sequences of modules in `O`. -/
theorem formalCharacter_eq_add_of_exact (hM : IsCategoryO R M) (hN : IsCategoryO R N)
    (hP : IsCategoryO R P) (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (g : N →ₗ⁅K,PresentedLieAlgebra R⁆ P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    formalCharacter hN = formalCharacter hM + formalCharacter hP := by
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = μ
  simp only [HahnSeries.coeff_add, coeff_formalCharacter, ← Nat.cast_add]
  congr 1
  let := hN.finiteDimensional_weightSpace μ
  let fμ : weightSpace R M μ →ₗ[K] weightSpace R N μ :=
    (f : M →ₗ[K] N).restrict (fun _ hm => f.apply_mem_kacMoodyWeightSpace hm)
  let gμ : weightSpace R N μ →ₗ[K] weightSpace R P μ :=
    (g : N →ₗ[K] P).restrict (fun _ hm => g.apply_mem_kacMoodyWeightSpace hm)
  have hfμ : Function.Injective fμ := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hgμ : Function.Surjective gμ := by
    intro p
    have hp : (p : P) ∈ (weightSpace R N μ).map (g : N →ₗ[K] P) := by
      rw [g.map_kacMoodyWeightSpace_of_surjective hg hN.iSup_weightSpace_eq_top]
      exact p.property
    obtain ⟨n, hn, heq⟩ := hp
    exact ⟨⟨n, hn⟩, Subtype.ext heq⟩
  have hexμ : Function.Exact fμ gμ := by
    intro n
    constructor
    · intro hn
      obtain ⟨m, hm⟩ := (hex (n : N)).mp (congrArg Subtype.val hn)
      have hmem : m ∈ weightSpace R M μ :=
        (f.apply_mem_kacMoodyWeightSpace_iff hf).mp (hm ▸ n.property)
      exact ⟨⟨m, hmem⟩, Subtype.ext hm⟩
    · rintro ⟨m, rfl⟩
      apply Subtype.ext
      exact (hex (f m)).mpr ⟨m, rfl⟩
  exact hexμ.finrank_eq_add hfμ hgμ

/-- The character of a module is the sum of the characters of a submodule and its quotient. -/
theorem formalCharacter_eq_submodule_add_quotient (hM : IsCategoryO R M)
    (N : LieSubmodule K (PresentedLieAlgebra R) M) :
    formalCharacter hM = formalCharacter (hM.lieSubmodule N) +
      formalCharacter (hM.quotient N) := by
  apply formalCharacter_eq_add_of_exact (hM.lieSubmodule N) hM (hM.quotient N)
    N.incl (LieSubmodule.Quotient.mk' N) N.injective_incl
    (LieSubmodule.Quotient.surjective_mk' N)
  intro m
  simp

end TauCeti.KacMoody
