/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.Pi

/-!
# Exactness of Hom into an injective module

A map into an injective module factors through `f` exactly when it vanishes on
`ker f`. In particular, precomposition with `f` has image the kernel of restriction
to `ker f`, so restriction identifies its cokernel with `Hom(ker f, I)`
(`LinearMap.cokernelEquivDualKer`). This applies to presenting maps that are not monomorphisms,
as occur in projective presentations over non-hereditary algebras. As a further consequence, an
annihilator inclusion characterizes the existence of a linear map with one prescribed value.
The identification is natural in commutative squares of kernels
(`LinearMap.cokernelEquivDualKer_symm_arrowCongr_comp`).
A nonzero map from a submodule into an injective module also yields a nonzero map from
the ambient module (`TauCeti.exists_ne_zero_of_submodule`).
-/

public section

namespace LinearMap

universe u v w t s

variable {R : Type u} [Ring R] {P : Type v} {Q : Type w} {I : Type t}
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup I] [Module R I] [Small.{t} R] [Module.Injective R I]

/-- A map into an injective module factors through `f` exactly when it kills `ker f`. -/
theorem exists_comp_eq_iff_ker_le (f : P →ₗ[R] Q) (g : P →ₗ[R] I) :
    (∃ h : Q →ₗ[R] I, h.comp f = g) ↔ ker f ≤ ker g := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ker_le_ker_comp f h
  · intro hg
    let g' := (ker f).liftQ g hg |>.comp f.quotKerEquivRange.symm.toLinearMap
    obtain ⟨h, hh⟩ := Module.Injective.extension_property R I _ _
      (range f).subtype (range f).injective_subtype g'
    refine ⟨h, LinearMap.ext fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hh ⟨f x, mem_range_self f x⟩
    simpa [g', quotKerEquivRange_symm_apply_image] using hx

/-- A map into an injective module kills the common kernel of a finite family exactly
when it is a sum of maps factoring through the family members. -/
theorem iInf_ker_le_iff_exists_eq_sum {ι : Type*} [Fintype ι] {Q' : ι → Type*}
    [∀ i, AddCommGroup (Q' i)] [∀ i, Module R (Q' i)]
    (f : (i : ι) → P →ₗ[R] Q' i) (g : P →ₗ[R] I) :
    (⨅ i, ker (f i)) ≤ ker g ↔
      ∃ h : (i : ι) → Q' i →ₗ[R] I, ∀ x, g x = ∑ i, h i (f i x) := by
  classical
  rw [← ker_pi, ← exists_comp_eq_iff_ker_le,
    ← (lsum R Q' ℕ (M := I)).toEquiv.exists_congr_right]
  refine exists_congr fun h => ?_
  simp only [LinearMap.ext_iff, LinearEquiv.coe_toEquiv, lsum_apply, comp_apply, eq_comm]
  refine forall_congr' fun x => ?_
  rw [LinearMap.sum_apply]
  simp only [comp_apply, proj_apply, pi_apply]

variable {k : Type s} [Semiring k] [Module k I] [SMulCommClass R k I]

/-- Precomposition into an injective module has image exactly the maps vanishing on
the kernel of the original map. The Hom spaces are linear over a semiring whose action
commutes with the module action. -/
theorem range_lcomp_eq_ker_lcomp_ker_subtype (f : P →ₗ[R] Q) :
    range (f.lcomp k I) = ker ((ker f).subtype.lcomp k I) := by
  ext g
  simp only [mem_range, mem_ker, lcomp_apply', exists_comp_eq_iff_ker_le,
    le_ker_iff_comp_subtype_eq_zero]

/-- **`Hom` into an injective module turns kernels into cokernels.** Restriction to `ker f`
identifies the cokernel of precomposition with `f` with `Hom_R(ker f, I)`. It is surjective
since `I` is injective, and its kernel is the image of precomposition with `f`. -/
noncomputable def cokernelEquivDualKer {S : Type*} [Ring S] [Module S I] [SMulCommClass R S I]
    (f : P →ₗ[R] Q) : ((P →ₗ[R] I) ⧸ range (f.lcomp S I)) ≃ₗ[S] (ker f →ₗ[R] I) :=
  Submodule.quotEquivOfEq _ _ (range_lcomp_eq_ker_lcomp_ker_subtype f) ≪≫ₗ
    ((ker f).subtype.lcomp S I).quotKerEquivOfSurjective fun u ↦
      Module.Injective.extension_property R I (ker f) P (ker f).subtype
        (ker f).injective_subtype u

@[simp]
theorem cokernelEquivDualKer_mk {S : Type*} [Ring S] [Module S I] [SMulCommClass R S I]
    (f : P →ₗ[R] Q) (u : P →ₗ[R] I) :
    cokernelEquivDualKer (S := S) f (Submodule.Quotient.mk u) = u.comp (ker f).subtype := by
  simp only [cokernelEquivDualKer, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact quotKerEquivOfSurjective_apply_mk _ _ u

variable {N : Type*} [AddCommGroup N] [Module R N]
  [Module k N] [SMulCommClass R k N] [CompatibleSMul N I k R]

/-- After embedding the coefficient module into an injective module, the inverse image
of the precomposition range is exactly the maps vanishing on the original kernel. -/
theorem comap_range_lcomp_compRight (f : P →ₗ[R] Q) (j : N →ₗ[R] I)
    (hj : Function.Injective j) :
    (range (f.lcomp k I)).comap (j.compRight k) =
      ker ((ker f).subtype.lcomp k N) := by
  rw [range_lcomp_eq_ker_lcomp_ker_subtype]
  ext F
  simp only [Submodule.mem_comap, mem_ker, lcomp_apply', compRight_apply]
  simpa only [comp_assoc, comp_zero] using
    (cancel_left (f := j) (g := F.comp (ker f).subtype) (g' := 0) hj)

section Naturality

variable {k : Type u} [CommRing k] {E : Type t} [AddCommGroup E] [Module k E] [Small.{t} k]
  [Module.Injective k E]

/-- Transport of functionals along `cokernelEquivDualKer`: if `κ₂ ∘ c = h ∘ κ₁` on the kernels
and `v` represents the functional `χ` through `κ₂`, then `v ∘ h` represents `χ ∘ c` through `κ₁`. -/
theorem cokernelEquivDualKer_symm_arrowCongr_comp {D₁ D₂ H₁ H₂ G₁ G₂ : Type*}
    [AddCommGroup D₁] [Module k D₁] [AddCommGroup D₂] [Module k D₂] [AddCommGroup H₁]
    [Module k H₁] [AddCommGroup H₂] [Module k H₂] [AddCommGroup G₁] [Module k G₁]
    [AddCommGroup G₂] [Module k G₂] {g₁ : H₁ →ₗ[k] G₁} {g₂ : H₂ →ₗ[k] G₂}
    (κ₁ : D₁ ≃ₗ[k] ker g₁) (κ₂ : D₂ ≃ₗ[k] ker g₂) {c : D₁ →ₗ[k] D₂} {h : H₁ →ₗ[k] H₂}
    (hc : ∀ x, (κ₂ (c x) : H₂) = h (κ₁ x)) {χ : D₂ →ₗ[k] E} {v : H₂ →ₗ[k] E}
    (hv : Submodule.Quotient.mk v =
      (cokernelEquivDualKer (S := k) g₂).symm (κ₂.arrowCongr (LinearEquiv.refl k E) χ)) :
    (cokernelEquivDualKer (S := k) g₁).symm (κ₁.arrowCongr (LinearEquiv.refl k E) (χ ∘ₗ c)) =
      Submodule.Quotient.mk (v ∘ₗ h) := by
  rw [LinearEquiv.symm_apply_eq, cokernelEquivDualKer_mk]
  ext u
  obtain ⟨x, rfl⟩ := κ₁.surjective u
  have hv' := LinearMap.congr_fun (congrArg (cokernelEquivDualKer (S := k) g₂) hv) (κ₂ (c x))
  rw [cokernelEquivDualKer_mk, LinearEquiv.apply_symm_apply] at hv'
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply] at hv' ⊢
  rw [← hc, hv']

end Naturality

end LinearMap

namespace TauCeti

universe u v w

/-- A linear map into an injective module can send `a` to `x` exactly when every scalar
killing `a` also kills `x`. -/
theorem exists_linearMap_apply_eq_iff_forall_smul_eq_zero {S : Type u} [Ring S]
    {M : Type w} [AddCommGroup M] [Module S M] {Q : Type v}
    [AddCommGroup Q] [Module S Q] [Small.{v} S] [Module.Injective S Q]
    {a : M} {x : Q} :
    (∃ f : M →ₗ[S] Q, f a = x) ↔ ∀ s : S, s • a = 0 → s • x = 0 := by
  simpa only [LinearMap.comp_toSpanSingleton,
    (LinearMap.toSpanSingleton_injective S Q).eq_iff, IsMemLE.le_iff_mem_imp_mem,
    LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] using
    (LinearMap.exists_comp_eq_iff_ker_le
      (LinearMap.toSpanSingleton S M a) (LinearMap.toSpanSingleton S Q x))

variable {R : Type*} [Ring R] {I : Type w} [AddCommGroup I] [Module R I]

/-- A nonzero map from a submodule into an injective module gives a nonzero map
from the ambient module. -/
theorem exists_ne_zero_of_submodule [Module.Injective R I]
    {M : Type*} [AddCommMonoid M] [Module R M] [Small.{w} M]
    {N : Submodule R M} {g : N →ₗ[R] I} (hg : g ≠ 0) :
    ∃ f : M →ₗ[R] I, f ≠ 0 := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  -- Transport the inclusion along equivalences into the universe of `I`.
  let a := Shrink.linearEquiv.{w} R M
  let b := Shrink.linearEquiv.{w} R N
  obtain ⟨f, hf⟩ := Module.Injective.out (a.symm.toLinearMap ∘ₗ N.subtype ∘ₗ b.toLinearMap)
    (a.symm.injective.comp (N.injective_subtype.comp b.injective))
    (g ∘ₗ b.toLinearMap)
  refine ⟨f ∘ₗ a.symm.toLinearMap, fun h ↦ hg ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := b.surjective x
  exact (hf y).symm.trans (LinearMap.congr_fun h (b y))

end TauCeti
