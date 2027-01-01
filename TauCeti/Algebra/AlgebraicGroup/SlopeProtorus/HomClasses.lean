/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hom.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Descent
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.CocharacterClass
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Weight
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Conjugacy classes of homomorphisms from the slope protorus

Let `G` be an affine group of finite type over a field `k` and let `D` be the slope protorus. This
file shows that the conjugacy classes of homomorphisms `D → G` are the same over all algebraically
closed extensions of `k`. A homomorphism `ν : D → G` over an algebraically closed field has a
positive multiple which is a cocharacter, and every cocharacter is conjugate to one with
coefficients algebraic over `k`, so `ν` is conjugate to such a homomorphism as well. This is how the
conjugacy class of a homomorphism over the completed maximal unramified extension of a local field,
such as the Newton morphism of an isocrystal with `G`-structure, is compared with classes over the
algebraic closure.

## Main results

* `TauCeti.SlopeProtorus.mapScalars_surjective`: for algebraically closed fields `K ⊆ M`, every
  conjugacy class over `M` comes from `K`.
* `TauCeti.SlopeProtorus.mapScalars_bijective`: the conjugacy classes of homomorphisms `D → G` do
  not change under an extension of algebraically closed fields.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open scoped TensorProduct

namespace TauCeti.SlopeProtorus

universe u

variable {k K M H : Type u} [Field k] [Field K] [IsAlgClosed K] [Algebra k K] [Field M]
  [IsAlgClosed M] [Algebra k M] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Conjugacy classes of homomorphisms `D → G` have no moduli**: for an embedding `ι : K → M` of
algebraically closed extensions of `k`, every conjugacy class over `M` comes from `K`. -/
theorem mapScalars_surjective (ι : K →ₐ[k] M) :
    Function.Surjective (DiagonalizableHomClasses.mapScalars ι :
      DiagonalizableHomClasses k H (Multiplicative ℚ) K → DiagonalizableHomClasses k H _ M) := by
  intro c
  induction c with | h f
  -- A multiple `n f` is a cocharacter `l`, so `f` is `l` after the character of slope `1/n`.
  obtain ⟨n, hn, l, hl, -⟩ := exists_pos_existsUnique_character_one_comp_eq f
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : (character M (n : ℚ)⁻¹).comp l = f := scale_comp_injective M hn' <| by
    simpa [inv_mul_cancel₀ hn'] using hl
  -- Some conjugate `μ` of `l` has coefficients algebraic over `k`, hence in `K`.
  obtain ⟨μ, hμ, hint⟩ := CocharacterClass.exists_ofHom_eq_forall_isIntegral_coeff
    (GaloisPoints.cocharacterClassEquiv k M (.of k H) (Quotient.mk _ l))
  rw [← Equiv.symm_apply_eq, GaloisPoints.cocharacterClassEquiv_symm_ofHom] at hμ
  obtain ⟨g, hg⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hμ.symm
  have hcoeff (h : H) (x : Multiplicative ℚ) :
      (((character M (n : ℚ)⁻¹).comp (g • l)) (1 ⊗ₜ h)).coeff x ∈ Set.range ι := by
    rw [hg, BialgHom.comp_apply, ← AddMonoidAlgebra.sum_coeff_single (μ.hom (1 ⊗ₜ h)),
      Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, sum_apply, ← AlgHom.mem_range']
    refine sum_mem fun m _ ↦ ?_
    rw [character_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact (hint h m).mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) ι
    · exact zero_mem _
  obtain ⟨f₀, hf₀⟩ := (BialgHom.exists_mapScalars_eq_iff ι.injective).2 hcoeff
  exact ⟨.mk f₀, by
    rw [DiagonalizableHomClasses.mapScalars_mk, hf₀, GaloisPoints.comp_smul_bialgHom, hf,
      DiagonalizableHomClasses.mk_smul]⟩

/-- **The conjugacy classes of homomorphisms `D → G` over two algebraically closed extensions of `k`
correspond to each other**, for an embedding of one into the other. -/
theorem mapScalars_bijective (ι : K →ₐ[k] M) :
    Function.Bijective (DiagonalizableHomClasses.mapScalars ι :
      DiagonalizableHomClasses k H (Multiplicative ℚ) K → DiagonalizableHomClasses k H _ M) :=
  ⟨DiagonalizableHomClasses.mapScalars_injective ι, mapScalars_surjective ι⟩

end TauCeti.SlopeProtorus
