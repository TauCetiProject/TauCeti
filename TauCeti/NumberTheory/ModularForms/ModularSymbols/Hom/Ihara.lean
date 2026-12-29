/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Parabolic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CompactIhara

/-!
# Ihara's lemma for parabolic cohomology

Let `p` be a prime not dividing `N`, let `A = diag(p, 1)`, and let `Γ` be a group with
`Γ₁(N) ≤ Γ ≤ Γ₀(N)`. There are two degeneracy maps from level `Γ ∩ Γ₀(p)` to level `Γ`: the
inclusion and `g ↦ A g A⁻¹` (`TauCeti.degeneracyConjHom`). This file determines the kernel of the
sum of the two pullbacks

`H¹_par(Γ, V)² → H¹_par(Γ ∩ Γ₀(p), V)`

on parabolic cohomology (`TauCeti.ModularSymbol.parabolicH1`) with trivial coefficients `V`. It is
the antidiagonal copy of the parabolic classes that restrict to zero on `Γ₁(N)`, which for
`Γ = Γ₀(N)` is the contribution of the Shimura subgroup in Ribet's theorem.

For `Γ = Γ₁(N)` the sum is injective, for every `V`. This is Ihara's lemma in the form of Ribet.
There is no condition on the characteristic of the coefficients, which may divide `N p`, and this
has an integral consequence: over a ring `R` for which `V` is torsion-free, the cokernel is
torsion-free too. For `N ≥ 5` the parabolic classes are the classes that extend over the cusps to
the compact modular curve `X₁(N)`.

A parabolic class with trivial coefficients is a character that vanishes on the elements of trace
`±2`, so these statements follow from those for characters in
`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CompactIhara`.

## Main definitions

* `TauCeti.ModularSymbol.parabolicDegeneracySum`: the sum of the two degeneracy pullbacks on
  parabolic cohomology with trivial coefficients.

## Main results

* `TauCeti.ModularSymbol.mem_ker_parabolicDegeneracySum_iff`: the kernel of the sum of the two
  degeneracy pullbacks from `H¹_par(Γ, V)²`.
* `TauCeti.ModularSymbol.parabolicDegeneracySum_Gamma1_injective`: **Ihara's lemma for parabolic
  cohomology**.
* `TauCeti.ModularSymbol.isTorsionFree_quotient_range_parabolicDegeneracySum_Gamma1`: the cokernel
  is torsion-free if the coefficients are.

## References

* K. Ribet, *Congruence relations between modular forms*, Proc. ICM Warsaw (1983), 503–514, §4,
  Theorem 4.1, Corollary 4.2 and Theorem 4.3.
* Y. Ihara, *On modular curves over finite fields*, in *Discrete subgroups of Lie groups and
  applications to moduli* (1975), 161–202.
-/

public section

noncomputable section

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

variable {N p : ℕ} {Γ : Subgroup SL(2, ℤ)} {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- The homomorphism `TauCeti.degeneracyConjHom` maps the stabiliser of every cusp into the
stabiliser of some cusp. -/
theorem exists_map_degeneracyConjHom_cuspStabilizer_le (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ)
    (h₀ : Γ ≤ Gamma0 N) (c : OnePoint ℚ) :
    ∃ c', (cuspStabilizer (Γ ⊓ Gamma0 p) c).map (degeneracyConjHom hpN h₁ h₀) ≤
      cuspStabilizer Γ c' := by
  -- the cusp `c'` is `∞` for `p = 0`, and `A c` with `A = diag(p, 1)` for `p ≠ 0`
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨OnePoint.infty, ?_⟩
    rintro _ ⟨g, -, rfl⟩
    simp [OnePoint.smul_infty_eq_self_iff]
  let A : GL (Fin 2) ℚ := GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) (mod_cast hp), 1]
  refine ⟨A • c, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have : NeZero p := ⟨hp⟩
  have hA : SpecialLinearGroup.mapGL ℚ (degeneracyConjHom hpN h₁ h₀ g : SL(2, ℤ)) =
      A * SpecialLinearGroup.mapGL ℚ (g : SL(2, ℤ)) * A⁻¹ := by
    refine Units.ext ?_
    rw [SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, algebraMap_int_eq,
      (degeneracyConjHom_eq_iff_map_eq_conj hpN h₁ h₀).1 rfl]
    simp only [A, Units.val_mul, ← map_inv, GeneralLinearGroup.coe_diagonal_apply, diagonal_fin_two]
    simp
  rw [mem_cuspStabilizer_iff, hA, mul_smul, inv_smul_smul, mul_smul, mem_cuspStabilizer_iff.1 hg]

variable (R V) in
/-- For `p` prime to `N` and `Γ₁(N) ≤ Γ ≤ Γ₀(N)`, the sum
`H¹_par(Γ, V) × H¹_par(Γ, V) → H¹_par(Γ ∩ Γ₀(p), V)` of the pullbacks along the inclusion and along
`TauCeti.degeneracyConjHom`, `(a, b; c, d) ↦ (a, p b; c / p, d)`, for trivial coefficients `V`. For
`p ≠ 0` the second homomorphism is `g ↦ A g A⁻¹`, where `A = diag(p, 1)`. -/
def parabolicDegeneracySum (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ) (h₀ : Γ ≤ Gamma0 N) :
    parabolicH1 (Representation.trivial R Γ V) × parabolicH1 (Representation.trivial R Γ V) →ₗ[R]
      parabolicH1 (Representation.trivial R ↥(Γ ⊓ Gamma0 p) V) :=
  (parabolicH1Res _ _ inf_le_left fun _ ↦ by simp only [Representation.isTrivial_def]).coprod
    (parabolicH1Map (degeneracyConjHom hpN h₁ h₀) (Rep.ofHom ⟨LinearMap.id, fun _ ↦ by ext; simp⟩)
      (exists_map_degeneracyConjHom_cuspStabilizer_le hpN h₁ h₀))

/-- The map `TauCeti.ModularSymbol.parabolicDegeneracySum` is the coproduct of the two degeneracy
pullbacks. -/
theorem parabolicDegeneracySum_def (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ) (h₀ : Γ ≤ Gamma0 N) :
    parabolicDegeneracySum R V hpN h₁ h₀ =
      (parabolicH1Res _ _ inf_le_left fun _ ↦ by simp only [Representation.isTrivial_def]).coprod
        (parabolicH1Map (degeneracyConjHom hpN h₁ h₀)
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ by ext; simp⟩)
          (exists_map_degeneracyConjHom_cuspStabilizer_le hpN h₁ h₀)) :=
  (rfl)

/-- The character of the sum of the two degeneracy pullbacks of `(x, y)` is the sum of the character
of `x` on `Γ ∩ Γ₀(p)` and of the pullback of the character of `y` along
`TauCeti.degeneracyConjHom`. -/
@[simp]
theorem parabolicCharacter_parabolicDegeneracySum (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ)
    (h₀ : Γ ≤ Gamma0 N) (x : parabolicH1 (Representation.trivial R Γ V) ×
      parabolicH1 (Representation.trivial R Γ V)) :
    parabolicCharacter (Representation.trivial R ↥(Γ ⊓ Gamma0 p) V)
        (parabolicDegeneracySum R V hpN h₁ h₀ x) =
      (parabolicCharacter (Representation.trivial R Γ V) x.1).comp
          (Subgroup.inclusion inf_le_left).toAdditive +
        (parabolicCharacter (Representation.trivial R Γ V) x.2).comp
          (degeneracyConjHom hpN h₁ h₀).toAdditive := by
  ext g
  simp [parabolicDegeneracySum_def]

/-- **The kernel of the sum of the two degeneracy pullbacks** on `H¹_par(Γ, V)²`, for a prime `p`
not dividing `N` and `Γ₁(N) ≤ Γ ≤ Γ₀(N)`, consists of the pairs `(x, -x)` for which the restriction
of `x` to `Γ₁(N)` is zero. -/
theorem mem_ker_parabolicDegeneracySum_iff [Fact p.Prime] (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ)
    (h₀ : Γ ≤ Gamma0 N) {x : parabolicH1 (Representation.trivial R Γ V) ×
      parabolicH1 (Representation.trivial R Γ V)} :
    x ∈ LinearMap.ker (parabolicDegeneracySum R V hpN h₁ h₀) ↔
      x.2 = -x.1 ∧ parabolicH1Res (Representation.trivial R Γ V)
        (Representation.trivial R (Gamma1 N) V) h₁
          (fun _ ↦ by simp only [Representation.isTrivial_def]) x.1 = 0 := by
  have hx (g : Γ) (hg : (g : SL(2, ℤ)).val.trace = 2) :
      parabolicCharacter (Representation.trivial R Γ V) x.1 (Additive.ofMul g) = 0 :=
    parabolicCharacter_apply_ofMul_eq_zero _ (by simp [hg])
  simp only [LinearMap.mem_ker, ← parabolicCharacter_inj, map_neg, map_zero,
    parabolicCharacter_parabolicDegeneracySum, parabolicCharacter_parabolicH1Res]
  rw [add_eq_zero_iff_eq_neg, ← AddMonoidHom.neg_comp,
    comp_inclusion_eq_comp_degeneracyConjHom_iff hpN h₁ h₀ fun g _ ↦ hx g, eq_comm,
    neg_eq_iff_eq_neg]
  refine and_congr_right' ?_
  simp only [DFunLike.ext_iff, Additive.forall, AddMonoidHom.comp_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, zero_apply]
  exact ⟨fun h g ↦ h (Subgroup.inclusion h₁ g) g.property, fun h g hg ↦ h ⟨g, hg⟩⟩

/-- **Ihara's lemma for parabolic cohomology.** For a prime `p` not dividing `N`, the sum
`H¹_par(Γ₁(N), V) × H¹_par(Γ₁(N), V) → H¹_par(Γ₁(N) ∩ Γ₀(p), V)` of the two degeneracy pullbacks is
injective, for every module `V` with trivial action. -/
theorem parabolicDegeneracySum_Gamma1_injective [Fact p.Prime] (hpN : p.Coprime N) :
    Function.Injective (parabolicDegeneracySum R V hpN le_rfl (Gamma1_le_Gamma0 N)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨h₂, h₁⟩ := (mem_ker_parabolicDegeneracySum_iff hpN le_rfl _).1 hx
  have hx₁ : x.1 = 0 := by simpa using h₁
  exact Prod.ext hx₁ (by rw [h₂, hx₁, neg_zero, Prod.snd_zero])

/-- **Saturation of the two degeneracy pullbacks.** For a prime `p` not dividing `N` and a
torsion-free `R`-module `V` with trivial action, the cokernel of the sum
`H¹_par(Γ₁(N), V) × H¹_par(Γ₁(N), V) → H¹_par(Γ₁(N) ∩ Γ₀(p), V)` of the two degeneracy pullbacks is
torsion-free. -/
theorem isTorsionFree_quotient_range_parabolicDegeneracySum_Gamma1 [Module.IsTorsionFree R V]
    [Fact p.Prime] (hpN : p.Coprime N) :
    Module.IsTorsionFree R (parabolicH1 (Representation.trivial R ↥(Gamma1 N ⊓ Gamma0 p) V) ⧸
      LinearMap.range (parabolicDegeneracySum R V hpN le_rfl (Gamma1_le_Gamma0 N))) := by
  refine Submodule.isTorsionFree_quotient_iff.mpr fun r z hr ⟨⟨x, y⟩, hxy⟩ ↦ ?_
  have hdvd := mem_and_mem_of_forall_add_mem hpN (DistribSMul.toAddMonoidHom V r).range
    (ψ := parabolicCharacter _ x) (φ := parabolicCharacter _ y)
    (fun g hg ↦ by
      rw [parabolicCharacter_apply_ofMul_eq_zero x (by simp [hg])]
      exact zero_mem _) fun g ↦ by
      simpa using (exists_smul_eq_iff_forall_parabolicCharacter hr.isSMulRegular).1 ⟨z, hxy.symm⟩
        (Additive.ofMul g)
  simp only [AddMonoidHom.mem_range, DistribSMul.toAddMonoidHom_apply] at hdvd
  obtain ⟨x, rfl⟩ := (exists_smul_eq_iff_forall_parabolicCharacter hr.isSMulRegular).2
    fun g ↦ (hdvd g).1
  obtain ⟨y, rfl⟩ := (exists_smul_eq_iff_forall_parabolicCharacter hr.isSMulRegular).2
    fun g ↦ (hdvd g).2
  refine ⟨(x, y), hr.isSMulRegular ?_⟩
  simpa only [← map_smul, Prod.smul_mk] using hxy

end TauCeti.ModularSymbol
