/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.Relative.StandardComplex.Basic
public import TauCeti.Algebra.Lie.Cohomology.StandardComplex.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Complement
import TauCeti.Algebra.Lie.Cohomology.StandardComplex.Exact
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.FreeModule.LinearOrder

/-!
# Exactness of the relative standard complex

Let `H` be a Lie subalgebra of a Lie algebra `L` over a commutative ring `R`, and suppose that `H`
has a complement `N` in `L` which is itself a Lie subalgebra, with `N` and `H` free `R`-modules.
For a Borel subalgebra `𝔟` of a split semisimple Lie algebra over a field, the opposite nilradical
`𝔫⁻` is such a complement.

By the Poincaré–Birkhoff–Witt theorem, multiplication `U(N) ⊗ U(H) → U(L)` is bijective
(`LieSubalgebra.isTensorProduct_mul`), so the induced module `U(L) ⊗_{U(H)} W` is `U(N) ⊗ W` as a
`U(N)`-module, for every `U(H)`-module `W` (`LieSubalgebra.tensorEquivBalancedExtension`). The
quotient map restricts to an isomorphism `N ≃ L/H` (`LieSubmodule.quotientEquivOfIsCompl`), so the
term `U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` of the relative standard complex is identified with the term
`U(N) ⊗ ⋀ᵏ N` of the standard complex of `N`, by `u ⊗ x₁ ∧ ⋯ ∧ xₖ ↦ u ⊗ [x₁] ∧ ⋯ ∧ [xₖ]`
(`TauCeti.LieAlgebra.relativeStandardComplex.equivOfIsCompl`). Since `N` is a Lie subalgebra, the
bracket of two elements of `N` stays in `N`, so these identifications carry the differential of the
standard complex of `N` to the relative differential
(`TauCeti.LieAlgebra.relativeStandardComplex.equivOfIsCompl_d`). In other words, restricted to
`U(N)`, the relative standard complex of `(L, H)` is the standard complex of `N`. The latter is
exact in positive degrees (`TauCeti.LieAlgebra.standardComplex.exact_d`), hence so is the former.
With exactness in degree zero (`TauCeti.LieAlgebra.relativeStandardComplex.exact_d_zero_ε`), the
augmented relative standard complex is then a resolution of the trivial module `R`.

The relative standard complex of `(𝔤, 𝔟)`, tensored with a finite-dimensional irreducible module, is
the standard resolution from which the weak Bernstein–Gelfand–Gelfand resolution is cut out by its
central character (`TauCeti.Algebra.Lie.HighestWeight.Verma.WeakBGG`); the tensor product is formed
in `TauCeti.Algebra.Lie.Cohomology.Relative.StandardComplex.Tensor`.

## Main definitions

* `TauCeti.LieAlgebra.relativeStandardComplex.equivOfIsCompl`: the `U(N)`-linear identification
  `U(N) ⊗ ⋀ᵏ N ≃ U(L) ⊗_{U(H)} ⋀ᵏ(L/H)`.

## Main results

* `TauCeti.LieAlgebra.relativeStandardComplex.free_of_isCompl`: the terms of the relative standard
  complex are free `R`-modules.
* `TauCeti.LieAlgebra.relativeStandardComplex.equivOfIsCompl_d`: the identification carries the
  differential of the standard complex of `N` to the differential of the relative standard complex.
* `TauCeti.LieAlgebra.relativeStandardComplex.exact_d`: the differentials of the relative standard
  complex are exact.
* `TauCeti.LieAlgebra.relativeStandardComplex.isComplemented_range_d`: their images are direct
  summands over `R`, so the augmented complex splits over `R`.
* `TauCeti.LieAlgebra.relativeStandardComplex_exactAt`: **the relative standard complex is exact
  in positive degrees**.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §6.1.
* A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*,
  Princeton University Press, 1995, Chapter II, §7.
-/

public section

open TensorProduct TauCeti

open scoped exteriorPower.LieAction BalancedExtension.LieAction

namespace TauCeti.LieAlgebra

universe u v

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "Q" H => L ⧸ LieSubalgebra.toLieSubmodule H

open scoped relativeStandardComplex

namespace relativeStandardComplex

variable {N H : LieSubalgebra R L} [Module.Free R N] [Module.Free R H]

/-- **The terms of the relative standard complex of `(L, H)` are those of the standard complex of a
complementary Lie subalgebra `N`.** If `N` and `H` are free `R`-modules that are complements in
`L`, then `u ⊗ x₁ ∧ ⋯ ∧ xₖ ↦ u ⊗ [x₁] ∧ ⋯ ∧ [xₖ]` is a `U(N)`-linear equivalence
`U(N) ⊗ ⋀ᵏ N ≃ U(L) ⊗_{U(H)} ⋀ᵏ(L/H)`, where `U(N)` acts on the right side through `U(N) → U(L)`.
It carries the differential of the standard complex of `N` to the relative differential
(`TauCeti.LieAlgebra.relativeStandardComplex.equivOfIsCompl_d`). -/
noncomputable def equivOfIsCompl (hNH : IsCompl N.toSubmodule H.toSubmodule) (k : ℕ) :
    _root_.UniversalEnvelopingAlgebra R N ⊗[R] ⋀[R]^k N ≃ₗ[_root_.UniversalEnvelopingAlgebra R N]
      BalancedExtension (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl))
        (⋀[R]^k (Q H)) :=
  (LinearEquiv.baseChange R _ _ _
      (LinearEquiv.ofBijective
        (exteriorPower.map k (H.toLieSubmodule.quotientEquivOfIsCompl N hNH.symm).symm)
        (exteriorPower.map_bijective
          (H.toLieSubmodule.quotientEquivOfIsCompl N hNH.symm).symm.bijective))).trans
    (LieSubalgebra.tensorEquivBalancedExtension N H _ hNH)

/-- The identification sends `u ⊗ x₁ ∧ ⋯ ∧ xₖ` to `u ⊗ [x₁] ∧ ⋯ ∧ [xₖ]`. -/
@[simp]
theorem equivOfIsCompl_tmul_ιMulti (hNH : IsCompl N.toSubmodule H.toSubmodule) {k : ℕ}
    (u : _root_.UniversalEnvelopingAlgebra R N) (v : Fin k → N) :
    equivOfIsCompl hNH k (u ⊗ₜ exteriorPower.ιMulti R k v) =
      BalancedExtension.tmul (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl))
        (UniversalEnvelopingAlgebra.map R N.incl u)
        (exteriorPower.ιMulti R k fun i ↦ LieSubmodule.Quotient.mk (v i : L)) := by
  simp only [equivOfIsCompl, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply, exteriorPower.map_apply_ιMulti,
    LieSubalgebra.tensorEquivBalancedExtension_tmul, LinearEquiv.coe_toLinearMap, Function.comp_def]
  -- `v i : N` is read as an element of the submodule `N.toSubmodule`, so the class of `v i` is
  -- computed by `LieSubmodule.quotientEquivOfIsCompl_symm_apply` with explicit arguments.
  congr 2
  funext i
  exact
    LieSubmodule.quotientEquivOfIsCompl_symm_apply H.toLieSubmodule N.toSubmodule hNH.symm (v i)

variable (H) in
/-- **The terms of the relative standard complex are free `R`-modules** when `H` has a complement in
`L` which is a Lie subalgebra, both free as `R`-modules: they are identified with `U(N) ⊗ ⋀ᵏ N`, and
`U(N)` is free by the Poincaré–Birkhoff–Witt theorem. -/
theorem free_of_isCompl (hNH : IsCompl N.toSubmodule H.toSubmodule) (k : ℕ) :
    Module.Free R
      (BalancedExtension (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl))
        (⋀[R]^k (Q H))) := by
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R N
  have : Module.Free R (_root_.UniversalEnvelopingAlgebra R N) := .of_basis b.pbwBasis
  exact .of_equiv ((equivOfIsCompl hNH k).restrictScalars R)

/-- **The identification commutes with the differentials.** Through `equivOfIsCompl`, the
differential of the standard complex of a complement `N` of `H` is the differential of the relative
standard complex of `(L, H)`. -/
theorem equivOfIsCompl_d (hNH : IsCompl N.toSubmodule H.toSubmodule) (k : ℕ)
    (t : _root_.UniversalEnvelopingAlgebra R N ⊗[R] ⋀[R]^(k + 1) N) :
    equivOfIsCompl hNH k (standardComplex.d R N k t) = d R H k (equivOfIsCompl hNH (k + 1) t) := by
  -- Both sides are additive in `t`, so it suffices to check `u ⊗ x₀ ∧ ⋯ ∧ xₖ`, on which both
  -- differentials are given by the same formula.
  have key : ((equivOfIsCompl hNH k).toLinearMap ∘ₗ standardComplex.d R N k).restrictScalars R =
      (d R H k).restrictScalars R ∘ₗ
        ((equivOfIsCompl hNH (k + 1)).restrictScalars R).toLinearMap := by
    refine TensorProduct.ext <| LinearMap.ext fun u ↦ exteriorPower.linearMap_ext <|
      AlternatingMap.ext fun v ↦ ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
      LinearEquiv.restrictScalars_apply]
    cases k with
    | zero =>
      rw [standardComplex.d_zero_tmul_ιMulti, equivOfIsCompl_tmul_ιMulti,
        equivOfIsCompl_tmul_ιMulti, d_zero_tmul_ιMulti, map_mul, UniversalEnvelopingAlgebra.map_ι]
      congr 2
      exact Subsingleton.elim _ _
    | succ k =>
      rw [standardComplex.d_succ_tmul_ιMulti, equivOfIsCompl_tmul_ιMulti, d_succ_tmul_ιMulti]
      simp only [map_add, map_sum, map_zsmul, equivOfIsCompl_tmul_ιMulti, map_mul,
        UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
      -- The first sums agree term by term. In the second, the bracket of two elements of `N` is
      -- computed in `L`.
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 3
      funext l
      cases l using Fin.cases with
      | zero => rw [Matrix.cons_val_zero, Matrix.cons_val_zero, LieSubalgebra.coe_bracket]
      | succ l => simp only [Matrix.cons_val_succ, Fin.removeNth_apply]
  exact congr($key t)

/-- **The differentials of the relative standard complex are exact** when `H` has a complement in
`L` which is a Lie subalgebra, both free as `R`-modules. -/
theorem exact_d (hNH : IsCompl N.toSubmodule H.toSubmodule) (k : ℕ) :
    Function.Exact (d R H (k + 1)) (d R H k) :=
  (Function.Exact.iff_of_ladder_linearEquiv (e₁ := (equivOfIsCompl hNH (k + 2)).restrictScalars R)
    (e₂ := (equivOfIsCompl hNH (k + 1)).restrictScalars R)
    (e₃ := (equivOfIsCompl hNH k).restrictScalars R)
    (f₁₂ := (standardComplex.d R N (k + 1)).restrictScalars R)
    (f₂₃ := (standardComplex.d R N k).restrictScalars R)
    (g₁₂ := (d R H (k + 1)).restrictScalars R) (g₂₃ := (d R H k).restrictScalars R)
    (LinearMap.ext fun t ↦ (equivOfIsCompl_d hNH (k + 1) t).symm)
    (LinearMap.ext fun t ↦ (equivOfIsCompl_d hNH k t).symm)).2 (standardComplex.exact_d k)

/-- **The relative standard complex splits over `R`.** The image of each differential of the
relative standard complex is a direct summand of the `R`-module it lies in, when `H` has a
complement in `L` which is a Lie subalgebra, both free as `R`-modules: the augmented complex is an
exact complex of free modules resolving `R`. -/
theorem isComplemented_range_d (hNH : IsCompl N.toSubmodule H.toSubmodule) (k : ℕ) :
    IsComplemented (LinearMap.range ((d R H k).restrictScalars R)) := by
  induction k with
  | zero =>
    -- The image of `d 0` is the kernel of the augmentation, a surjection onto `R`.
    rw [(exact_d_zero_ε R H).linearMap_ker_eq.symm]
    exact LinearMap.isComplemented_ker_of_surjective _ (ε_surjective R H)
  | succ k ih =>
    -- The image of `d (k + 1)` is the kernel of `d k` onto its image, a summand of a free module.
    have := free_of_isCompl H hNH k
    have := Module.Projective.of_isCompl ih.choose_spec
    rw [((exact_d hNH k).rangeRestrict (f := (d R H (k + 1)).restrictScalars R)
      (g := (d R H k).restrictScalars R)).linearMap_ker_eq.symm]
    exact LinearMap.isComplemented_ker_of_surjective _ (LinearMap.surjective_rangeRestrict _)

end relativeStandardComplex

/-- **The relative standard complex is exact in positive degrees.** Let `H` be a Lie subalgebra of
`L` with a complement `N` that is a Lie subalgebra, both free as `R`-modules. Then the relative
standard complex `⋯ → U(L) ⊗_{U(H)} ⋀²(L/H) → U(L) ⊗_{U(H)} (L/H) → U(L) ⊗_{U(H)} ⋀⁰(L/H)` is
exact in every positive degree. -/
theorem relativeStandardComplex_exactAt {N H : LieSubalgebra R L}
    (hNH : IsCompl N.toSubmodule H.toSubmodule) [Module.Free R N] [Module.Free R H] (k : ℕ) :
    (relativeStandardComplex R H).ExactAt (k + 1) :=
  (relativeStandardComplex_exactAt_succ_iff R H k).2 (relativeStandardComplex.exact_d hNH k)

end TauCeti.LieAlgebra
