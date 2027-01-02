/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Opposite duals of finite projective modules

For a left module `M` over a possibly noncommutative semiring `R`, the dual
`Hom_R(M, R)` is a left `Rᵐᵒᵖ`-module, with scalars acting on the values on the right.
This file proves that this dual is finite projective when `M` is finite projective.
In particular, the duals of the projectives in a finite projective presentation are again
finite projectives, as required when forming the Auslander–Bridger transpose.

## Main results

* `TauCeti.exists_sum_dual_smul_eq_self`, `TauCeti.exists_sum_dual_smul_eq`: the dual basis
  lemma, pointwise for projective and uniformly for finite projective modules.
  `TauCeti.exists_sum_dual_smul_eq_of_span_eq_top` takes the basis from a given spanning set.
* `TauCeti.oppositeDual_free`: the opposite dual of a finite free module is free.
* `TauCeti.oppositeDual_projective`: the opposite dual of a finite projective module is projective.
* `TauCeti.oppositeDual_finite`: the opposite dual of a finite projective module is finite.

* `TauCeti.sum_apply_smul_eq_of_sum_dual_smul_eq`: a dual family over a commutative
  semiring reconstructs linear forms as well as vectors.

## References

* M. Auslander, M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969), Section 2.1.
-/

public section

namespace TauCeti

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Dual basis lemma, pointwise.** Every element `x` of a projective module is a finite sum
`x = ∑ⱼ φⱼ(x) • bⱼ` for some elements `bⱼ` and functionals `φⱼ`, which may depend on `x`. For
finite projective modules they can be chosen uniformly, see `TauCeti.exists_sum_dual_smul_eq`. -/
theorem exists_sum_dual_smul_eq_self [Module.Projective R M] (x : M) :
    ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → Module.Dual R M), ∑ j, φ j x • b j = x := by
  obtain ⟨n, b, a, h⟩ := (LinearMap.toSpanSingleton R M x).exists_comp_comp_eq_self_of_projective
  refine ⟨n, fun j ↦ a (Pi.single j 1), fun j ↦ LinearMap.proj j ∘ₗ b, ?_⟩
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply,
    one_smul, ← map_smul, ← map_sum, ← pi_eq_sum_univ'] using LinearMap.congr_fun h 1

-- The free case transports the coordinates `Module.Basis.oppositeDualEquiv`. The other cases use
-- `Module.Finite.exists_comp_eq_id_of_projective`, following the retract argument of
-- `Module.dual_projective` and `Module.dual_finite` for commutative scalars.

variable [Module.Finite R M]

/-- The dual of a finite free left module is free over the opposite semiring. -/
instance oppositeDual_free [Module.Free R M] :
    Module.Free Rᵐᵒᵖ (Module.Dual R M) :=
  .of_equiv (Module.Free.chooseBasis R M).oppositeDualEquiv.symm

/-- **Dual basis for a finite projective module, with prescribed generators.** If a set `s` spans a
finite projective module, there are finitely many elements `bⱼ` of `s` and functionals `φⱼ` with
`x = ∑ⱼ φⱼ(x) • bⱼ` for every `x`. -/
theorem exists_sum_dual_smul_eq_of_span_eq_top [Module.Projective R M] {s : Set M}
    (hs : Submodule.span R s = ⊤) :
    ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → Module.Dual R M),
      (∀ j, b j ∈ s) ∧ ∀ x, ∑ j, φ j x • b j = x := by
  obtain ⟨t, hts, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).1
    (hs ▸ Module.Finite.fg_top)
  have hb : Submodule.span R (Set.range ((↑) ∘ t.equivFin.symm : Fin t.card → M)) = ⊤ := by
    rw [t.equivFin.symm.surjective.range_comp, Subtype.range_coe, ← ht, hs]
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property
    (Fintype.linearCombination R ((↑) ∘ t.equivFin.symm : Fin t.card → M)) .id
    (LinearMap.range_eq_top.1 (by rw [Fintype.range_linearCombination, hb]))
  exact ⟨_, _, fun j ↦ LinearMap.proj j ∘ₗ φ, fun j ↦ hts (t.equivFin.symm j).property,
    fun x ↦ by simpa only [Fintype.linearCombination_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.id_apply, Function.comp_apply] using LinearMap.congr_fun hφ x⟩

/-- **Dual basis for a finite projective module.** There are finitely many elements `bⱼ` and
functionals `φⱼ` with `x = ∑ⱼ φⱼ(x) • bⱼ` for every `x`. -/
theorem exists_sum_dual_smul_eq [Module.Projective R M] :
    ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → Module.Dual R M), ∀ x, ∑ j, φ j x • b j = x := by
  obtain ⟨n, b, φ, -, h⟩ := exists_sum_dual_smul_eq_of_span_eq_top (R := R) (M := M)
    Submodule.span_univ
  exact ⟨n, b, φ, h⟩

/-- A dual family reconstructing every vector also reconstructs every linear form. -/
theorem sum_apply_smul_eq_of_sum_dual_smul_eq {A V ι : Type*} [CommSemiring A]
    [AddCommMonoid V] [Module A V] [Fintype ι] {x : ι → V} {y : ι → Module.Dual A V}
    (hx : ∀ z, ∑ i, y i z • x i = z) (f : Module.Dual A V) :
    ∑ i, f (x i) • y i = f := by
  ext z
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    mul_comm] using congrArg f (hx z)

/-- The opposite dual of a finite projective module is a retract of the opposite dual of a
finite free module. -/
private theorem exists_oppositeDual_retract [Module.Projective R M] :
    ∃ (n : ℕ) (i : Module.Dual R M →ₗ[Rᵐᵒᵖ] Module.Dual R (Fin n → R))
      (s : Module.Dual R (Fin n → R) →ₗ[Rᵐᵒᵖ] Module.Dual R M), s ∘ₗ i = .id := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨n, f.lcomp Rᵐᵒᵖ R, g.lcomp Rᵐᵒᵖ R, ?_⟩
  ext φ x
  simp [← LinearMap.comp_apply f g, hfg]

/-- The dual of a finite projective left module is projective over the opposite semiring. -/
instance oppositeDual_projective [Module.Projective R M] :
    Module.Projective Rᵐᵒᵖ (Module.Dual R M) :=
  have ⟨_, i, s, hsi⟩ := exists_oppositeDual_retract (R := R) (M := M)
  .of_split i s hsi

/-- The dual of a finite projective left module is finitely generated over the opposite semiring. -/
instance oppositeDual_finite [Module.Projective R M] :
    Module.Finite Rᵐᵒᵖ (Module.Dual R M) :=
  have ⟨n, i, s, hsi⟩ := exists_oppositeDual_retract (R := R) (M := M)
  have := Module.Finite.equiv (Pi.basisFun R (Fin n)).oppositeDualEquiv.symm
  .of_surjective s (LinearMap.surjective_of_comp_eq_id i s hsi)

end TauCeti
