/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.Finite
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# The free quotient of a module

Let `R` be a principal ideal domain and `M` an `R`-module. Suppose that a free module `R^ι` of
finite rank embeds into `M` with cokernel of finite exponent: some nonzero `r ∈ R` carries all of
`M` into the image. Then `M` modulo its torsion is free of rank `#ι`, that is
`M ⧸ torsion R M ≃ R^ι`. No finiteness of `M` is assumed: multiplication by `r` embeds
`M ⧸ torsion R M` into `R^ι`, which already makes it finitely generated.

This is how the rank of a module is computed from an explicit lattice of finite index, for
instance the rank `[L : ℚ_p] + 1` of the `p`-adic completion of the multiplicative group of a
`p`-adic field from the logarithm on its deep units.

For a finitely generated module `M` over a principal ideal domain, `M ⧸ torsion R M` is free of
finite rank, and two facts let it stand in for `M`. Linear maps into a torsion-free module do not
see the torsion of `M`, so they are the linear maps out of `M ⧸ torsion R M`; and multiplication
by a suitable nonzero divisor `a` on `M` factors through `M ⧸ torsion R M`, so that over a
principal ideal domain `a` annihilates the `Ext` groups of positive degree out of `M`. Together
with Mathlib's `dualTensorHom_bijective` for finite free modules, the first gives
`Hom(M, R) ⊗ N = Hom(M, N)` for a torsion-free `N`, even though `M` may have torsion. Since
`M ⧸ torsion R M` is projective, a linear map out of `M` that kills its torsion lifts along every
surjection.

The double dual does not see the torsion of `M` either. For a finitely generated module `M` over a
domain, the kernel of the evaluation map from `M` to its double dual is the torsion of `M`. This
map is surjective when `M ⧸ torsion R M` is reflexive, for instance for finitely generated `M` over
a principal ideal domain.

## Main results

* `TauCeti.nonempty_quotient_torsion_linearEquiv_of_injective_of_smul_mem_range`: if
  `f : R^ι → M` is injective and `r • M ⊆ range f` for some `r ≠ 0`, then `M ⧸ torsion R M ≃ R^ι`.
* `TauCeti.bijective_lcomp_mkQ_torsion`: linear maps into a torsion-free module are the linear
  maps out of `M ⧸ torsion R M`.
* `TauCeti.exists_comp_mkQ_torsion_eq_smul`: for finitely generated `M` over a Noetherian ring,
  multiplication by some nonzero divisor factors through `M ⧸ torsion R M`.
* `TauCeti.exists_comp_eq_of_torsion_le_ker`: for finitely generated `M` over a principal ideal
  domain, a linear map killing the torsion of `M` lifts along every surjection.
* `MonoidHom.exists_comp_eq_of_forall_isOfFinOrder`: the case of `ℤ`, for commutative groups written
  multiplicatively.
* `TauCeti.dualTensorHom_bijective_of_isTorsionFree`: for finitely generated `M` over a principal
  ideal domain and torsion-free `N`, `dualTensorHom : Dual R M ⊗ N → (M →ₗ[R] N)` is bijective.
* `TauCeti.Module.Dual.ker_eval_eq_torsion`: over a domain, the kernel of `M → Dual R (Dual R M)`
  is the torsion of `M` when `M ⧸ torsion R M` is finitely generated.
* `TauCeti.Module.Dual.eval_surjective_of_isReflexive_quotient_torsion`: `M → Dual R (Dual R M)`
  is surjective when `M ⧸ torsion R M` is reflexive.
* `TauCeti.Module.dual_finrank_eq_of_free_quotient_torsion`: `M` and its dual have the same rank
  when `M ⧸ torsion R M` is free.
* `TauCeti.dualTensorHomEquivOfIsTorsionFree`: the resulting linear equivalence
  `Dual R M ⊗ N ≃ₗ[R] (M →ₗ[R] N)`, and `TauCeti.dualTensorAddMonoidHomEquivOfIsTorsionFree`: its
  form `Dual ℤ M ⊗ N ≃+ (M →+ N)` for abelian groups.
-/

public section

namespace TauCeti

open _root_.Submodule
open scoped TensorProduct

variable {R M ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Finite ι]

/-- Over a principal ideal domain `R`, if an injective linear map `f : R^ι → M` has cokernel
killed by some nonzero `r ∈ R`, then `M` modulo its torsion is free on `ι`. -/
theorem nonempty_quotient_torsion_linearEquiv_of_injective_of_smul_mem_range
    {f : (ι → R) →ₗ[R] M} (hf : Function.Injective f) {r : R} (hr : r ≠ 0)
    (hrf : ∀ x, r • x ∈ LinearMap.range f) :
    Nonempty ((M ⧸ torsion R M) ≃ₗ[R] (ι → R)) := by
  -- `φ x = f⁻¹ (r • x)`; it kills the torsion of `M`, and `φ ∘ f = r • id`.
  let φ : M →ₗ[R] (ι → R) := (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
    (r • LinearMap.id).codRestrict (LinearMap.range f) hrf
  have hφ (x : M) : f (φ x) = r • x := by
    simp [φ]
  have hφf (y : ι → R) : φ (f y) = r • y := hf (by rw [hφ, map_smul])
  have hr0 : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr
  -- `φ` descends to an injection `M ⧸ torsion R M → R^ι`, so that quotient is finite free of
  -- rank at most `#ι`; `f` descends to an injection the other way.
  let h := (torsion R M).liftQ φ φ.torsion_le_ker
  have hh : Function.Injective h := by
    refine (injective_iff_map_eq_zero h).mpr fun q hq ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [liftQ_apply] at hq
      rw [Quotient.mk_eq_zero]
      exact ⟨⟨r, hr0⟩, by rw [Submonoid.smul_def, ← hφ, hq, map_zero]⟩
  have hg : Function.Injective ((torsion R M).mkQ ∘ₗ f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ker_mkQ, eq_bot_iff,
      ← isTorsionFree_iff_torsion_eq_bot.mp inferInstance]
    exact (Submodule.comap_torsion_of_comp_eq_smul hr0 hφf).le
  have : Module.Finite R (M ⧸ torsion R M) := .of_injective h hh
  exact ⟨LinearEquiv.ofFinrankEq _ _ (le_antisymm (LinearMap.finrank_le_finrank_of_injective hh)
    (LinearMap.finrank_le_finrank_of_injective hg))⟩

section TorsionFreeQuotient

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Precomposition with the quotient map `M → M ⧸ torsion R M` identifies the linear maps out of
`M ⧸ torsion R M` with the linear maps out of `M`, when the target `N` is torsion-free: a linear
map into `N` vanishes on the torsion of `M`. Precomposition is linear over every semiring `S` that
acts on `N` and commutes with `R`. -/
theorem bijective_lcomp_mkQ_torsion (S : Type*) [Semiring S] [Module S N] [SMulCommClass R S N]
    [Module.IsTorsionFree R N] : Function.Bijective ((torsion R M).mkQ.lcomp S N) :=
  ⟨fun _ _ h ↦ linearMap_qext _ h, fun f ↦ ⟨(torsion R M).liftQ f f.torsion_le_ker, by ext; simp⟩⟩

open scoped nonZeroDivisors in
/-- **Multiplication by a nonzero divisor factors through the torsion-free quotient.** For a
finitely generated module `M` over a Noetherian ring `R`, some `a ∈ R⁰` annihilates the torsion of
`M`, so multiplication by `a` on `M` factors through `M ⧸ torsion R M`. Over a principal ideal
domain that quotient is free (`Module.free_of_finite_type_torsion_free'`), so `a • id` factors
through a free module; for a finitely generated abelian group, `a` can be the exponent of its
torsion subgroup. -/
theorem exists_comp_mkQ_torsion_eq_smul [IsNoetherianRing R] [Module.Finite R M] :
    ∃ a ∈ R⁰, ∃ g : (M ⧸ torsion R M) →ₗ[R] M, g ∘ₗ (torsion R M).mkQ = a • LinearMap.id := by
  obtain ⟨a, ha, hT⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite (R := R)
    (M := torsion R M) (S := R⁰) torsion_isTorsion
  exact ⟨a, ha, (torsion R M).liftQ (a • LinearMap.id) fun x hx ↦ by simpa using @hT ⟨x, hx⟩,
    by ext; simp⟩

/-- **Lifting maps that kill torsion.** Let `M` be a finitely generated module over a principal
ideal domain `R`. A linear map `φ : M → Q` that vanishes on the torsion of `M` lifts along every
surjection `g : N → Q`: it factors through `M ⧸ torsion R M`, which is free
(`Module.free_of_finite_type_torsion_free'`), hence projective. For instance a homomorphism from a
finitely generated abelian group to `ℚ ⧸ ℤ` that kills torsion lifts to `ℚ`. -/
theorem exists_comp_eq_of_torsion_le_ker [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R M] {Q : Type*} [AddCommGroup Q] [Module R Q] {g : N →ₗ[R] Q}
    (hg : Function.Surjective g) {φ : M →ₗ[R] Q} (hφ : torsion R M ≤ LinearMap.ker φ) :
    ∃ ψ : M →ₗ[R] N, g ∘ₗ ψ = φ := by
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property g ((torsion R M).liftQ φ hφ) hg
  exact ⟨ψ ∘ₗ (torsion R M).mkQ, by rw [← LinearMap.comp_assoc, hψ, liftQ_mkQ]⟩

/-- A homomorphism of commutative groups `M → Q`, with `M` finitely generated, that kills the
elements of finite order of `M` lifts along every surjection `P → Q`. This is
`TauCeti.exists_comp_eq_of_torsion_le_ker` over `ℤ`, in multiplicative notation. -/
theorem _root_.MonoidHom.exists_comp_eq_of_forall_isOfFinOrder {M P Q : Type*} [CommGroup M]
    [Group.FG M] [CommGroup P] [CommGroup Q] {g : P →* Q} (hg : Function.Surjective g)
    {φ : M →* Q} (hφ : ∀ x, IsOfFinOrder x → φ x = 1) : ∃ ψ : M →* P, g.comp ψ = φ := by
  have : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_torsion_le_ker
    (g := (MonoidHom.toAdditive g).toIntLinearMap)
    (by rwa [AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_surjective_iff])
    (φ := (MonoidHom.toAdditive φ).toIntLinearMap) fun x hx ↦ by
      induction x with | ofMul x =>
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
        toMul_ofMul, hφ x (isOfFinAddOrder_ofMul_iff.1 (mem_torsion_int_iff.1 hx)), ofMul_one]
  refine ⟨MonoidHom.toAdditive.symm ψ.toAddMonoidHom, MonoidHom.ext fun x ↦ ?_⟩
  simpa using congrArg Additive.toMul (LinearMap.congr_fun hψ (.ofMul x))

variable (R M) in
/-- **The double dual sees a module up to torsion.** Let `M` be a module over a domain `R` such that
`M ⧸ torsion R M` is finitely generated. Then the kernel of the evaluation map
`M → Dual R (Dual R M)` is the torsion submodule. -/
theorem Module.Dual.ker_eval_eq_torsion [IsDomain R] [Module.Finite R (M ⧸ torsion R M)] :
    LinearMap.ker (Module.Dual.eval R M) = torsion R M := by
  refine le_antisymm (fun x hx ↦ (Quotient.mk_eq_zero _).mp ?_)
    (Module.Dual.eval R M).torsion_le_ker
  refine TauCeti.Module.Dual.injective_eval_of_finite (R := R) (M := M ⧸ torsion R M)
    (LinearMap.ext fun f ↦ ?_)
  simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (f ∘ₗ (torsion R M).mkQ)

variable (R M) in
/-- If `M ⧸ torsion R M` is reflexive, then the evaluation map `M → Dual R (Dual R M)` is
surjective. The hypothesis holds for a finitely generated module over a principal ideal domain,
because `M ⧸ torsion R M` is then finite free. -/
theorem Module.Dual.eval_surjective_of_isReflexive_quotient_torsion
    [Module.IsReflexive R (M ⧸ torsion R M)] :
    Function.Surjective (Module.Dual.eval R M) := by
  intro F
  obtain ⟨x, hx⟩ := (Module.bijective_dual_eval R (M ⧸ torsion R M)).surjective
    (F ∘ₗ (torsion R M).mkQ.lcomp R R)
  obtain ⟨m, rfl⟩ := (torsion R M).mkQ_surjective x
  refine ⟨m, LinearMap.ext fun f ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (bijective_lcomp_mkQ_torsion R (N := R)).surjective f
  simpa using LinearMap.congr_fun hx g

variable (R M) in
/-- If `M ⧸ torsion R M` is free, then `M` has the same rank as its dual, although it may have
torsion. The hypothesis holds for a finitely generated module over a principal ideal domain. -/
theorem Module.dual_finrank_eq_of_free_quotient_torsion [Module.Free R (M ⧸ torsion R M)] :
    Module.finrank R (Module.Dual R M) = Module.finrank R M := by
  rw [← (LinearEquiv.ofBijective _
      (bijective_lcomp_mkQ_torsion R (M := M) (N := R))).finrank_eq,
    ← finrank_quotient_eq_of_le_torsion (le_refl (torsion R M))]
  exact TauCeti.Module.dual_finrank_eq _ _

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R N]

open _root_.Module in
/-- **`dualTensorHom` for a finitely generated module over a principal ideal domain**: if `M` is
finitely generated and `N` is torsion-free, `dualTensorHom : Dual R M ⊗[R] N → (M →ₗ[R] N)` is
bijective, although `M` may have torsion. Neither side sees the torsion of `M`
(`TauCeti.bijective_lcomp_mkQ_torsion`), and `M ⧸ torsion R M` is finite free, where Mathlib's
`dualTensorHom_bijective` applies. For instance `Hom(A, ℤ) ⊗ ℚ = Hom(A, ℚ)` for a finitely
generated abelian group `A`. -/
theorem dualTensorHom_bijective_of_isTorsionFree : Function.Bijective (dualTensorHom R M N) := by
  have he : Function.Bijective ((torsion R M).mkQ.dualMap.rTensor N) :=
    ((LinearEquiv.ofBijective _ (bijective_lcomp_mkQ_torsion R (N := R))).rTensor N).bijective
  refine (Function.Bijective.of_comp_iff _ he).mp ?_
  rw [← LinearMap.coe_comp, dualTensorHom_comp_rTensor_dualMap, LinearMap.coe_comp]
  exact (bijective_lcomp_mkQ_torsion R).comp dualTensorHom_bijective

variable (R M N) in
/-- For a finitely generated module `M` over a principal ideal domain and a torsion-free module
`N`, `dualTensorHom` as a linear equivalence `Dual R M ⊗[R] N ≃ₗ[R] (M →ₗ[R] N)`. For a finite
projective module `M` over any commutative semiring, use Mathlib's `dualTensorHomEquiv`. -/
noncomputable def dualTensorHomEquivOfIsTorsionFree :
    Module.Dual R M ⊗[R] N ≃ₗ[R] (M →ₗ[R] N) :=
  .ofBijective (dualTensorHom R M N) dualTensorHom_bijective_of_isTorsionFree

/-- The equivalence `dualTensorHomEquivOfIsTorsionFree` is given by `dualTensorHom`. -/
@[simp]
theorem dualTensorHomEquivOfIsTorsionFree_apply (x : Module.Dual R M ⊗[R] N) :
    dualTensorHomEquivOfIsTorsionFree R M N x = dualTensorHom R M N x :=
  (rfl)

/-- The inverse of `dualTensorHomEquivOfIsTorsionFree` is a left inverse of `dualTensorHom`. -/
@[simp]
theorem dualTensorHomEquivOfIsTorsionFree_symm_dualTensorHom (x : Module.Dual R M ⊗[R] N) :
    (dualTensorHomEquivOfIsTorsionFree R M N).symm (dualTensorHom R M N x) = x := by
  rw [← dualTensorHomEquivOfIsTorsionFree_apply, LinearEquiv.symm_apply_apply]

/-- The inverse of `dualTensorHomEquivOfIsTorsionFree` is a right inverse of `dualTensorHom`. -/
@[simp]
theorem dualTensorHom_dualTensorHomEquivOfIsTorsionFree_symm (f : M →ₗ[R] N) :
    dualTensorHom R M N ((dualTensorHomEquivOfIsTorsionFree R M N).symm f) = f := by
  rw [← dualTensorHomEquivOfIsTorsionFree_apply, LinearEquiv.apply_symm_apply]

end TorsionFreeQuotient

section AddMonoidHom

variable (M N : Type*) [AddCommGroup M] [Module.Finite ℤ M] [AddCommGroup N]
  [Module.IsTorsionFree ℤ N]

/-- For a finitely generated abelian group `M` and a torsion-free abelian group `N`,
`Hom(M, ℤ) ⊗ N` is the group of additive maps `M → N`. This is the case `R = ℤ` of
`TauCeti.dualTensorHomEquivOfIsTorsionFree`, with values in additive maps. -/
noncomputable def dualTensorAddMonoidHomEquivOfIsTorsionFree :
    Module.Dual ℤ M ⊗[ℤ] N ≃+ (M →+ N) :=
  ((dualTensorHomEquivOfIsTorsionFree ℤ M N).trans (addMonoidHomLequivInt ℤ).symm).toAddEquiv

variable {M N}

/-- The equivalence `dualTensorAddMonoidHomEquivOfIsTorsionFree` is given by `dualTensorHom`. -/
@[simp]
theorem dualTensorAddMonoidHomEquivOfIsTorsionFree_apply (x : Module.Dual ℤ M ⊗[ℤ] N) :
    dualTensorAddMonoidHomEquivOfIsTorsionFree M N x =
      (dualTensorHom ℤ M N x).toAddMonoidHom := by
  simp [dualTensorAddMonoidHomEquivOfIsTorsionFree]

/-- The inverse of `dualTensorAddMonoidHomEquivOfIsTorsionFree` is a left inverse of
`dualTensorHom`. -/
@[simp]
theorem dualTensorAddMonoidHomEquivOfIsTorsionFree_symm_dualTensorHom
    (x : Module.Dual ℤ M ⊗[ℤ] N) :
    (dualTensorAddMonoidHomEquivOfIsTorsionFree M N).symm
      (dualTensorHom ℤ M N x).toAddMonoidHom = x := by
  rw [← dualTensorAddMonoidHomEquivOfIsTorsionFree_apply, AddEquiv.symm_apply_apply]

/-- The inverse of `dualTensorAddMonoidHomEquivOfIsTorsionFree` is a right inverse of
`dualTensorHom`. -/
@[simp]
theorem dualTensorHom_dualTensorAddMonoidHomEquivOfIsTorsionFree_symm (f : M →+ N) :
    dualTensorHom ℤ M N ((dualTensorAddMonoidHomEquivOfIsTorsionFree M N).symm f) =
      f.toIntLinearMap := by
  simp [dualTensorAddMonoidHomEquivOfIsTorsionFree]

end AddMonoidHom

end TauCeti
