/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.Finiteness.Projective

/-!
# Cokernels of isogenies of finite projective modules

Let `R` be a commutative ring and `S` a multiplicative set of nonzerodivisors of `R`. An *isogeny*
of finitely generated projective `R`-modules is a linear map `f : P₁ → P₀` which becomes an
isomorphism over the localization `A` of `R` at `S`. It is then injective, and its cokernel `Q` is
finitely generated and `S`-torsion. This file proves that the modules `Q` which arise in this way
are exactly the finitely generated `S`-torsion modules of projective dimension at most one. The
zero module is included.

For `R = W(k)` the Witt vectors of a perfect ring and `S` the powers of `p`, these are the
quotients of the lattices parametrized by the Witt vector affine Grassmannian of `GL_n`
(Bhatt–Scholze, §7).

In general a finitely generated module of projective dimension at most one need not be finitely
presented, even over a coherent ring: take `R = ∏ k` over `ℕ` for a field `k`, and `Q = R ⧸ ⨁ k`. If
`Q` is torsion, it has a resolution of length at most one by finitely generated projective modules,
with no coherence assumption on `R`
(`TauCeti.Module.isFPD_one_iff_finite_and_hasProjectiveDimensionLE`): the kernel `K` of a surjection
`Rⁿ → Q` is projective and contains `s Rⁿ` for a nonzerodivisor `s`, so no nonzero functional on `K`
vanishes on this finitely generated submodule, and `K` is finitely generated. In terms of
`TauCeti.Module.IsFPD`, the cokernels of isogenies are the `S`-torsion modules that are `1`-fpd.

The class is stable under base change to every `R`-algebra `R'` in which the elements of `S` stay
nonzerodivisors: `R' ⊗[R] Q` is again `1`-fpd, and torsion for the image of `S`
(`TauCeti.Module.isFPD_one_and_isTorsion'_baseChange`). The algebra `R'` need not be flat over `R`;
the map between the Witt vectors of two perfect rings is an example.

## Main results

* `TauCeti.Module.isFPD_one_iff_finite_and_hasProjectiveDimensionLE`: a torsion module is `1`-fpd
  exactly when it is finitely generated of projective dimension at most one.
* `TauCeti.Module.isFPD_one_quotient_range_of_baseChange_bijective`: the cokernel of an isogeny is
  `1`-fpd.
* `TauCeti.Module.isFPD_one_and_isTorsion'_iff_exists_isogeny`: the `S`-torsion `1`-fpd modules are
  the cokernels of isogenies.
* `TauCeti.Module.exists_isogeny_iff_finite_and_isTorsion'_and_hasProjectiveDimensionLE`:
  the cokernels of isogenies are the finitely generated `S`-torsion modules of projective dimension
  at most one.
* `TauCeti.Module.isFPD_one_and_isTorsion'_baseChange`: base change of `S`-torsion `1`-fpd
  modules, that is, of cokernels of isogenies.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §7.
-/

public section

namespace TauCeti.Module

open CategoryTheory Function LinearMap TensorProduct

universe u v

variable {R : Type u} [CommRing R]

/-- **Torsion modules of projective dimension at most one.** A torsion module over a commutative
ring has a resolution `0 → P₁ → P₀ → Q → 0` by finitely generated projective modules exactly when
it is finitely generated and has projective dimension at most one. The ring need not be coherent. -/
theorem isFPD_one_iff_finite_and_hasProjectiveDimensionLE {Q : Type v} [AddCommGroup Q]
    [Module R Q] [Small.{v} R] (hQ : Module.IsTorsion R Q) :
    IsFPD R Q 1 ↔ Module.Finite R Q ∧ HasProjectiveDimensionLE (ModuleCat.of R Q) 1 := by
  suffices h : Module.Finite R Q →
      (IsFPD R Q 1 ↔ HasProjectiveDimensionLE (ModuleCat.of R Q) 1) from
    ⟨fun hF ↦ have := hF.isPseudoCoherentOver.finite; ⟨this, (h this).mp hF⟩,
      fun hF ↦ (h hF.1).mpr hF.2⟩
  intro _
  -- Both sides say that the kernel `K` of a surjection from a finite free module is projective,
  -- the left one also that `K` is finitely generated.
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R Q
  let e := Shrink.linearEquiv.{v} R (Fin k → R)
  have : Module.Finite R (Shrink.{v} (Fin k → R)) := .equiv e.symm
  have : Module.Projective R (Shrink.{v} (Fin k → R)) := .of_equiv e.symm
  let g := π ∘ₗ e.toLinearMap
  have hg : Surjective g := hπ.comp e.surjective
  rw [IsFPD.succ_iff_ker (m := 0) hg, IsFPD.zero_iff, g.hasProjectiveDimensionLE_succ_iff_ker hg 0,
    ← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective,
    and_iff_right_iff_imp]
  intro _
  exact .of_projective_submodule_of_isTorsion_quotient (ker g)
    ((g.quotKerEquivOfSurjective hg).isTorsion'_iff.mpr hQ)

section Isogeny

variable {S : Submonoid R} (hS : S ≤ nonZeroDivisors R) (A : Type*) [CommRing A] [Algebra R A]
  [IsLocalization S A]
include hS

/-- **The cokernel of an isogeny is `1`-fpd.** If a map `f : P₁ → P₀` of projective modules with
`P₀` finitely generated becomes bijective over the localization of `R` at a set of nonzerodivisors,
then `P₀ ⧸ range f` is `1`-fpd. The module `P₁` is not assumed finitely generated. -/
theorem isFPD_one_quotient_range_of_baseChange_bijective {P₁ P₀ : Type*} [AddCommGroup P₁]
    [Module R P₁] [Module.Projective R P₁] [AddCommGroup P₀] [Module R P₀]
    [Module.Finite R P₀] [Module.Projective R P₀] {f : P₁ →ₗ[R] P₀}
    (hf : Bijective (f.baseChange A)) : IsFPD R (P₀ ⧸ range f) 1 := by
  obtain ⟨hinj, hcoker⟩ := (f.baseChange_bijective_iff_injective_and_isTorsion'_coker A hS).mp hf
  let e := LinearEquiv.ofInjective f hinj
  have : Module.Projective R (range f) := .of_equiv e
  have : Module.Finite R (range f) :=
    .of_projective_submodule_of_isTorsion_quotient (range f) (hcoker.mono hS)
  exact (IsFPD.succ_iff_ker (Submodule.mkQ_surjective _)).mpr
    (IsFPD.of_projective.of_equiv (.ofEq _ _ (Submodule.ker_mkQ _).symm))

variable {Q : Type v} [AddCommGroup Q] [Module R Q]

/-- **Isogeny cokernels as `1`-fpd torsion modules.** Let `S` be a multiplicative set of
nonzerodivisors of `R`. A module `Q` is `S`-torsion and has a resolution by finitely generated
projective modules of length at most one exactly when it is the cokernel of a map
`f : P₁ → P₀` of finitely generated projective modules that becomes bijective over the localization
`A` of `R` at `S`. -/
theorem isFPD_one_and_isTorsion'_iff_exists_isogeny :
    IsFPD R Q 1 ∧ Module.IsTorsion' Q S ↔
      ∃ (P₁ P₀ : Type u) (_ : AddCommGroup P₁) (_ : Module R P₁) (_ : AddCommGroup P₀)
        (_ : Module R P₀) (f : P₁ →ₗ[R] P₀) (g : P₀ →ₗ[R] Q),
        (Module.Finite R P₁ ∧ Module.Projective R P₁) ∧
        (Module.Finite R P₀ ∧ Module.Projective R P₀) ∧
        Bijective (f.baseChange A) ∧ Exact f g ∧ Surjective g := by
  constructor
  · rintro ⟨h, hQ⟩
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R Q
    have hK := IsFPD.zero_iff.mp ((IsFPD.succ_iff_ker hg).mp h)
    have := hK.2
    refine ⟨ker g, Fin k → R, _, _, _, _, (ker g).subtype, g, hK, ⟨inferInstance, inferInstance⟩,
      ((ker g).subtype.baseChange_bijective_iff_injective_and_isTorsion'_coker A hS).mpr
        ⟨(ker g).injective_subtype, ?_⟩, exact_subtype_ker_map g, hg⟩
    rw [Submodule.range_subtype]
    exact (g.quotKerEquivOfSurjective hg).isTorsion'_iff.mpr hQ
  · rintro ⟨P₁, P₀, _, _, _, _, f, g, ⟨_, _⟩, ⟨_, _⟩, hf, hfg, hg⟩
    let e := hfg.linearEquivOfSurjective hg
    exact ⟨(isFPD_one_quotient_range_of_baseChange_bijective hS A hf).of_equiv e,
      e.isTorsion'_iff.mp (f.baseChange_bijective_iff_isTorsion' S A |>.mp hf).2⟩

/-- **The isogeny cokernel criterion.** Let `S` be a multiplicative set of nonzerodivisors of `R`.
A module `Q` is the cokernel of a map of finitely generated projective modules that becomes
bijective over the localization `A` of `R` at `S` exactly when it is finitely generated, `S`-torsion
and of projective dimension at most one. -/
theorem exists_isogeny_iff_finite_and_isTorsion'_and_hasProjectiveDimensionLE [Small.{v} R] :
    (∃ (P₁ P₀ : Type u) (_ : AddCommGroup P₁) (_ : Module R P₁) (_ : AddCommGroup P₀)
        (_ : Module R P₀) (f : P₁ →ₗ[R] P₀) (g : P₀ →ₗ[R] Q),
        (Module.Finite R P₁ ∧ Module.Projective R P₁) ∧
        (Module.Finite R P₀ ∧ Module.Projective R P₀) ∧
        Bijective (f.baseChange A) ∧ Exact f g ∧ Surjective g) ↔
      Module.Finite R Q ∧ Module.IsTorsion' Q S ∧
        HasProjectiveDimensionLE (ModuleCat.of R Q) 1 := by
  rw [← isFPD_one_and_isTorsion'_iff_exists_isogeny hS A, and_comm (a := Module.IsTorsion' Q S),
    ← and_assoc]
  exact and_congr_left fun hQ ↦
    isFPD_one_iff_finite_and_hasProjectiveDimensionLE (hQ.mono hS)

end Isogeny

/-- **Base change of isogeny cokernels.** Let `Q` be a `1`-fpd `S`-torsion `R`-module, and `R'` an
`R`-algebra, not necessarily flat, in which every element of `S` is a nonzerodivisor. Then
`R' ⊗[R] Q` is `1`-fpd over `R'` and torsion for the image of `S` in `R'`. -/
theorem isFPD_one_and_isTorsion'_baseChange {S : Submonoid R} {Q : Type*} [AddCommGroup Q]
    [Module R Q] (h : IsFPD R Q 1) (hQ : Module.IsTorsion' Q S) (R' : Type*) [CommRing R']
    [Algebra R R'] (hS : Algebra.algebraMapSubmonoid R' S ≤ nonZeroDivisors R') :
    IsFPD R' (R' ⊗[R] Q) 1 ∧
      Module.IsTorsion' (R' ⊗[R] Q) (Algebra.algebraMapSubmonoid R' S) := by
  refine ⟨?_, hQ.baseChange R'⟩
  have := h.isPseudoCoherentOver.finite
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R Q
  obtain ⟨_, _⟩ := IsFPD.zero_iff.mp ((IsFPD.succ_iff_ker hg).mp h)
  obtain ⟨s, hs, hsQ⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite hQ
  -- `s` multiplies `Rᵏ` into `ker g`, and acts injectively on the projective `R'`-module
  -- `R' ⊗[R] ker g`.
  have hreg : IsSMulRegular (R' ⊗[R] ker g) s := fun x y hxy ↦
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R' ⊗[R] ker g)
      (hS (Algebra.mem_algebraMapSubmonoid_of_mem ⟨s, hs⟩))
      (by simpa only [algebraMap_smul] using hxy)
  refine .cokernel (f := (ker g).subtype.baseChange R') (g := g.baseChange R') ?_ ?_ ?_
    .of_projective (IsFPD.of_projective.mono zero_le_one)
  · rw [baseChange_eq_lTensor]
    refine lTensor_injective_of_forall_smul_mem_range (ker g).injective_subtype (fun x ↦ ?_) hreg
    rw [Submodule.range_subtype, mem_ker, map_smul, hsQ]
  · rw [baseChange_eq_lTensor, baseChange_eq_lTensor]
    exact lTensor_exact R' (exact_subtype_ker_map g) hg
  · rw [baseChange_eq_lTensor]
    exact lTensor_surjective R' hg

end TauCeti.Module
