/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.MaurerCartan.Action
public import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.Current.InnerAutomorphism
import TauCeti.Algebra.Lie.Current.Perfect
import TauCeti.Algebra.Lie.Perfect
import TauCeti.LinearAlgebra.End.Exp
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Unipotent elements of a Maurer–Cartan action fix the centre

Let `Φ` be an invariant symmetric form on a Lie algebra `L` over a commutative ring `R`, and let a
group `Γ` act on the formal currents `L⸨t⸩` by a Maurer–Cartan action
(`TauCeti.CurrentAlgebra.MaurerCartanAction`). Then `Γ` acts on the residue central extension
`ĝ = L⸨t⸩ ⊕ R K`, on `U = U(ĝ) / (ι K - a)` and on its completion `Û`.

Call `g ∈ Γ` unipotent when it acts on the currents by the exponential of `ad x`, for a current `x`.
Since `IsNilpotent.exp` is invertible only at nilpotent elements, `ad x` is then nilpotent
(`TauCeti.CurrentAlgebra.MaurerCartanAction.isNilpotent_ad_of_eq_exp_ad`). Suppose that `L` is
perfect. Then `g` acts on `ĝ` by the exponential of `ad (x, 0)`: both automorphisms lift the action
of `g` on currents and fix `K`, and such a lift is unique. Thus the logarithmic derivative of `g`
need not be computed. The result on inner automorphisms of `Û`
(`TauCeti.CurrentAlgebra.apply_eq_self_of_commute_of_exp_ad`) shows that `g` fixes every element of
`Û` commuting with `x`, in particular the centre. Hence all products of unipotent elements fix the
centre.

For an `L` which is not perfect the conclusion can fail: the constant currents of a torus are
central, and a loop may translate them by scalars
(`TauCeti.CurrentAlgebra.envelopingAut_loopMaurerCartanAction_envelopingι_of_isCocomm`).

## Main results

* `TauCeti.CurrentAlgebra.MaurerCartanAction.congr_toMonoidHom_apply_eq_exp_ad`: unipotent elements
  stay unipotent under transport along an isomorphism of Lie algebras.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.lift_eq_expAd`: the affine action of a unipotent
  element is inner.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.completedEnvelopingAut_apply_eq_self_of_commute`: a
  unipotent element fixes the elements of `Û` commuting with its generator.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.completedEnvelopingAut_apply_eq_self_of_mem_closure`:
  products of unipotent elements fix the centre of `Û` pointwise.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra, and §10.1, for its
  action on the categories of modules with a fixed central character.
-/

public section

noncomputable section

open scoped LaurentSeries
open LieAlgebra TauCeti.LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra.MaurerCartanAction

variable {R L Γ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Group Γ]
  {Φ : LinearMap.BilinForm R L} (ρ : MaurerCartanAction Γ Φ)

local notation "C" => currentAlgebra R L

variable [Module ℚ (currentAlgebra R L)]

/-- If an element of the group acts on currents by the exponential of `ad x`, then `ad x` is
nilpotent: the action is invertible, and `IsNilpotent.exp` is invertible only at nilpotent
elements. -/
theorem isNilpotent_ad_of_eq_exp_ad {g : Γ} {x : C}
    (hg : ∀ u, ρ.toMonoidHom g u = IsNilpotent.exp (ad R C x) u) : IsNilpotent (ad R C x) := by
  rw [← IsNilpotent.isUnit_exp_iff, Module.End.isUnit_iff, ← funext hg]
  exact (ρ.toMonoidHom g).bijective

/-- Under transport along an isomorphism `e : L ≃ L'`, an element which acts on currents by the
exponential of `ad x` acts by the exponential of `ad (e x)`. -/
theorem congr_toMonoidHom_apply_eq_exp_ad {L' : Type*} [LieRing L'] [LieAlgebra R L']
    [Module ℚ (currentAlgebra R L')] {Ψ : LinearMap.BilinForm R L'} (e : L ≃ₗ⁅R⁆ L')
    (h : Ψ.compl₁₂ (e : L →ₗ[R] L') (e : L →ₗ[R] L') = Φ) {g : Γ} {x : C}
    (hg : ∀ u, ρ.toMonoidHom g u = IsNilpotent.exp (ad R C x) u) (u : currentAlgebra R L') :
    (ρ.congr e h).toMonoidHom g u =
      IsNilpotent.exp (ad R (currentAlgebra R L') (e.baseChange R⸨X⸩ x)) u := by
  let E := ((e.baseChange R⸨X⸩).restrictScalars R).toLinearEquiv.toLinearMap
  have hE (w : C) : E w = e.baseChange R⸨X⸩ w := LieEquiv.restrictScalars_apply (R := R) _ w
  have hx := ρ.isNilpotent_ad_of_eq_exp_ad hg
  have hx' : IsNilpotent (ad R (currentAlgebra R L') (e.baseChange R⸨X⸩ x)) := by
    rwa [← LieEquiv.restrictScalars_apply (R := R), LieEquiv.isNilpotent_ad_apply_iff]
  rw [congr_toMonoidHom_apply, hg, ← hE, Module.End.map_exp _ hx hx' E fun w ↦ by
    rw [hE, hE, ad_apply, ad_apply, LieEquiv.map_lie], hE, ← LieEquiv.baseChange_symm,
    LieEquiv.apply_symm_apply]

variable (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

/-- **The affine action of a unipotent element is inner.** Suppose that `L` is perfect and that `g`
acts on currents by the exponential of `ad x` for an ad-nilpotent current `x`. Then the action of
`g` on the residue central extension is the exponential of the adjoint action of `(x, 0)`. In
particular the central correction by the crossed homomorphism is the one produced by the brackets of
the extension. -/
theorem lift_eq_expAd
    [LieAlgebra ℚ (LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs))]
    (hperfect : derivedSeries R L 1 = ⊤) {g : Γ} {x : C} (hx : IsNilpotent (ad R C x))
    (hg : ∀ u, ρ.toMonoidHom g u = IsNilpotent.exp (ad R C x) u) :
    ρ.lift hΦ hΦs g = expAd (ofProd _ (x, 0))
      ((ofTwoCocycle.isNilpotent_ad_ofProd_iff _).2 hx).exists_pow_apply_eq_zero := by
  have hnil := (ofTwoCocycle.isNilpotent_ad_ofProd_iff
    (twoCocycleOfBilinear R L Φ hΦ hΦs) (m := 0)).2 hx
  have hproj : (ofTwoCocycle.proj _).comp (ρ.lift hΦ hΦs g).toLieHom =
      (ofTwoCocycle.proj _).comp (expAd _ hnil.exists_pow_apply_eq_zero).toLieHom := by
    refine LieHom.ext fun v ↦ ?_
    rw [LieHom.comp_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.coe_toLieHom,
      proj_lift, hg, expAd_apply _ hnil]
    refine (Module.End.map_exp _ hnil hx _ (fun w ↦ ?_) v).symm
    rw [ad_apply, ad_apply, LieHom.map_lie, ofTwoCocycle.proj_apply _ (ofProd _ _),
      Equiv.symm_apply_apply]
  refine LieEquiv.ext fun v ↦ ?_
  obtain ⟨⟨u, z⟩, rfl⟩ := (ofProd _).surjective v
  -- The two lifts agree on the currents, which lie in the derived ideal, and both fix `K`.
  have hu := LieHom.apply_eq_of_comp_eq_of_ker_le_center_of_mem_derivedSeries _ _ _
    (ofTwoCocycle.ker_proj_le_center _) hproj
    (ofProd_current_mem_derivedSeries R L Φ hΦ hΦs hperfect u)
  rw [LieEquiv.coe_toLieHom, LieEquiv.coe_toLieHom] at hu
  rw [ofTwoCocycle.ofProd_eq_add_smul_centralElement, map_add, map_add, map_smul, map_smul, hu,
    lift_centralElement, expAd_apply_of_lie_eq_zero _
      ((LieModule.mem_maxTrivSubmodule R _ _ _).1 (ofTwoCocycle.centralElement_mem_center _) _)]

variable [Algebra ℚ R] (a : R)

/-- **A unipotent element fixes the elements commuting with its generator.** Suppose that `L` is
perfect and that `g` acts on currents by the exponential of `ad x` for a current `x`. Then `g` fixes
every element of the completed enveloping algebra which commutes with `x`. -/
theorem completedEnvelopingAut_apply_eq_self_of_commute (hperfect : derivedSeries R L 1 = ⊤)
    {g : Γ} {x : C} (hg : ∀ u, ρ.toMonoidHom g u = IsNilpotent.exp (ad R C x) u)
    {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : Commute (toCompletedEnveloping Φ hΦ hΦs a (envelopingι _ a x)) z) :
    ρ.completedEnvelopingAut hΦ hΦs a g z = z := by
  let _ := ratLieAlgebra R (LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs))
  have hx := ρ.isNilpotent_ad_of_eq_exp_ad hg
  refine apply_eq_self_of_commute_of_exp_ad hx (φ := (ρ.envelopingAut hΦ hΦs a g).toAlgHom)
    (fun v ↦ ?_) (ρ := (ρ.completedEnvelopingAut hΦ hΦs a g).toAlgHom)
    (ρ.continuous_completedEnvelopingAut hΦ hΦs a g)
    (ρ.completedEnvelopingAut_toCompletedEnveloping hΦ hΦs a g) hz
  rw [← expAd_apply _ ((ofTwoCocycle.isNilpotent_ad_ofProd_iff _).2 hx),
    ← ρ.lift_eq_expAd hΦ hΦs hperfect hx hg]
  exact ρ.envelopingAut_ι ..

/-- **Products of unipotent elements fix the centre of the completed enveloping algebra.** Suppose
that `L` is perfect. Then every element of the subgroup generated by the elements which act on
currents by the exponential of `ad x`, for a current `x`, fixes the centre of the completed
enveloping algebra pointwise, at every central value `a`. -/
theorem completedEnvelopingAut_apply_eq_self_of_mem_closure (hperfect : derivedSeries R L 1 = ⊤)
    {g : Γ} (hg : g ∈ Subgroup.closure
      {g : Γ | ∃ x : C, ∀ u, ρ.toMonoidHom g u = IsNilpotent.exp (ad R C x) u})
    {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)) :
    ρ.completedEnvelopingAut hΦ hΦs a g z = z := by
  -- The elements which fix `z` form a subgroup.
  have h : Subgroup.closure {g : Γ | ∃ x : C, ∀ u,
      ρ.toMonoidHom g u = IsNilpotent.exp (ad R C x) u} ≤
      (MulAction.stabilizer _ z).comap (ρ.completedEnvelopingAut hΦ hΦs a) := by
    refine (Subgroup.closure_le _).2 fun g ⟨x, hg⟩ ↦ ?_
    rw [SetLike.mem_coe, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact ρ.completedEnvelopingAut_apply_eq_self_of_commute hΦ hΦs a hperfect hg
      (Subalgebra.mem_center_iff.1 hz _)
  simpa only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] using h hg

end TauCeti.CurrentAlgebra.MaurerCartanAction
