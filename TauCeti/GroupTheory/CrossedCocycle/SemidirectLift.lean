/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.Algebra.Group.End
public import TauCeti.Algebra.Group.Hom.Lift.Cocycle
public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.Topology.Algebra.Group.Semidirect.Product

/-!
# Lifts to a semidirect product through a central extension of the normal factor

Let `G` act on a group `N` by `φ`, let `G'` act on `N'` by `φ'`, and let `f : N → N'` be equivariant
along an injective homomorphism `g : G → G'`. Suppose that the kernel `Z` of `f` is central in `N`.
The kernel of the induced homomorphism `N ⋊ G → N' ⋊ G'` is `Z`, but `Z` is in general not central
in `N ⋊ G`: an element `(n, a)` acts on it by conjugation as `a` does.

So two homomorphisms `s, s' : Γ → N ⋊ G` with the same image in `N' ⋊ G'` differ by a crossed
cocycle `c : Γ → Z`, with `s' γ = c γ * s γ`, for the action of `Γ` on `Z` through its projection
to `G`. This action does not depend on the choice of the lift `s`. The crossed cocycle is a
homomorphism if the action is trivial, but not in general.

## Main definitions

* `SemidirectProduct.kerAction`: the action of `G` on the kernel of an equivariant homomorphism.
* `SemidirectProduct.kerMapEquiv`: the kernel of `N → N'` is the kernel of `N ⋊ G → N' ⋊ G'`.
* `SemidirectProduct.centralLiftEquiv`: the homomorphisms with the same image as `s` are the crossed
  cocycles with values in the kernel.

## Main results

* `SemidirectProduct.continuous_centralLiftEquiv_iff`: for a continuous `s`, continuous crossed
  cocycles correspond to continuous homomorphisms.
* `SemidirectProduct.existsUnique_crossedCocycle_of_map_eq`: two continuous homomorphisms with the
  same image differ by a unique crossed cocycle, which is continuous.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, §I.5.
-/

public section

open TauCeti

namespace SemidirectProduct

variable {N N' G G' : Type*} [Group N] [Group N'] [Group G] [Group G'] {φ : G →* MulAut N}
  {φ' : G' →* MulAut N'} (f : N →* N') (g : G →* G')
  (h : ∀ a, f.comp (φ a).toMonoidHom = (φ' (g a)).toMonoidHom.comp f)

/-- The action of `G` on the kernel of an equivariant homomorphism `N → N'`. -/
def kerAction : G →* MulAut f.ker :=
  φ.restrictMulAut f.ker fun a n hn ↦ by
    have ha : f (φ a n) = φ' (g a) (f n) := DFunLike.congr_fun (h a) n
    rw [MonoidHom.mem_ker, ha, MonoidHom.mem_ker.1 hn, map_one]

@[simp]
theorem coe_kerAction_apply (a : G) (z : f.ker) : (kerAction f g h a z : N) = φ a z :=
  MonoidHom.restrictMulAut_apply_coe ..

variable {g}

/-- If `G → G'` is injective, then the kernel of `N → N'` is the kernel of `N ⋊ G → N' ⋊ G'`, by the
inclusion of the normal factor. -/
noncomputable def kerMapEquiv (hg : Function.Injective g) : f.ker ≃* (map f g h).ker :=
  (f.ker.equivMapOfInjective inl inl_injective).trans
    (MulEquiv.subgroupCongr (ker_map_of_injective_right f h hg).symm)

@[simp]
theorem coe_kerMapEquiv_apply (hg : Function.Injective g) (z : f.ker) :
    (kerMapEquiv f h hg z : N ⋊[φ] G) = inl (z : N) := by
  simp [kerMapEquiv]

@[simp]
theorem coe_kerMapEquiv_symm_apply (hg : Function.Injective g) (x : (map f g h).ker) :
    ((kerMapEquiv f h hg).symm x : N) = (x : N ⋊[φ] G).left := by
  obtain ⟨z, rfl⟩ := (kerMapEquiv f h hg).surjective x
  rw [MulEquiv.symm_apply_apply, coe_kerMapEquiv_apply, left_inl]

variable {Γ : Type*} [Monoid Γ] {f}

/-- **Lifts through a central extension of the normal factor are crossed cocycles.** Let `N → N'` be
equivariant along an injective homomorphism `G → G'`, with central kernel `Z`. For a homomorphism
`s : Γ → N ⋊ G`, the crossed cocycles `c` with values in `Z`, for the action of `Γ` on `Z` through
its projection to `G`, correspond to the homomorphisms `γ ↦ c γ * s γ` with the same image in
`N' ⋊ G'` as `s`. -/
noncomputable def centralLiftEquiv (hg : Function.Injective g) (hf : f.ker ≤ Subgroup.center N)
    (s : Γ →* N ⋊[φ] G) :
    CrossedCocycle ((kerAction f g h).comp (rightHom.comp s)) ≃
      (map f g h).LiftThrough ((map f g h).comp s) :=
  (CrossedCocycle.mapEquiv (kerMapEquiv f h hg) fun γ z ↦ Subtype.ext <| by
    have hz := Subgroup.mem_center_iff.1 (hf (kerAction f g h (s γ).right z).property) (s γ).left
    rw [coe_kerAction_apply] at hz
    simp only [MonoidHom.comp_apply, MulAut.conjNormal_apply, coe_kerMapEquiv_apply,
      mul_inl_mul_inv, coe_kerAction_apply, rightHom_eq_right, hz, mul_inv_cancel_right]).trans
    (MonoidHom.LiftThrough.crossedCocycleEquiv rfl rfl)

variable (hg : Function.Injective g) (hf : f.ker ≤ Subgroup.center N) (s : Γ →* N ⋊[φ] G)

/-- The homomorphism of a crossed cocycle `c` is `γ ↦ c γ * s γ`. -/
@[simp]
theorem coe_centralLiftEquiv_apply (c : CrossedCocycle ((kerAction f g h).comp (rightHom.comp s)))
    (γ : Γ) : (centralLiftEquiv h hg hf s c).val γ = inl (c γ : N) * s γ := by
  simp [centralLiftEquiv]

/-- The crossed cocycle of a homomorphism `s'` with the same image as `s` is the quotient of the
components of `s'` and `s` in the normal factor. -/
@[simp]
theorem coe_centralLiftEquiv_symm_apply
    (s' : (map f g h).LiftThrough ((map f g h).comp s)) (γ : Γ) :
    ((centralLiftEquiv h hg hf s).symm s' γ : N) = (s'.val γ).left * (s γ).left⁻¹ := by
  obtain ⟨c, rfl⟩ := (centralLiftEquiv h hg hf s).surjective s'
  simp

/-- The unit crossed cocycle corresponds to `s` itself. -/
@[simp]
theorem centralLiftEquiv_one : (centralLiftEquiv h hg hf s 1).val = s :=
  MonoidHom.ext fun γ ↦ by simp

/-- Gauge of the crossed cocycle by `z` is conjugation of the homomorphism by `z`. -/
theorem centralLiftEquiv_smul_apply (z : f.ker)
    (c : CrossedCocycle ((kerAction f g h).comp (rightHom.comp s))) (γ : Γ) :
    (centralLiftEquiv h hg hf s (z • c)).val γ =
      inl (z : N) * (centralLiftEquiv h hg hf s c).val γ * (inl (z : N))⁻¹ := by
  rw [centralLiftEquiv, Equiv.trans_apply, CrossedCocycle.mapEquiv_smul,
    MonoidHom.LiftThrough.crossedCocycleEquiv_smul,
    MonoidHom.LiftThrough.conjugation_coe_smul_apply, coe_kerMapEquiv_apply, Equiv.trans_apply]

/-- For a continuous `s`, the homomorphism of a crossed cocycle is continuous exactly when the
crossed cocycle is. -/
theorem continuous_centralLiftEquiv_iff [TopologicalSpace Γ] [TopologicalSpace N]
    [IsTopologicalGroup N] [TopologicalSpace G] (hs : Continuous s)
    (c : CrossedCocycle ((kerAction f g h).comp (rightHom.comp s))) :
    Continuous (centralLiftEquiv h hg hf s c).val ↔ Continuous c := by
  obtain ⟨hl, hr⟩ := continuous_iff.1 hs
  simp only [continuous_iff, coe_centralLiftEquiv_apply, mul_left, mul_right, left_inl, right_inl,
    map_one, MulAut.one_apply, one_mul, hr, and_true]
  exact ⟨fun hc ↦ continuous_induced_rng.2 <| (hc.mul hl.inv).congr fun γ ↦ by simp,
    fun hc ↦ (continuous_subtypeVal.comp hc).mul hl⟩

include hg hf in
/-- **Two continuous lifts through a central extension of the normal factor differ by a unique
crossed cocycle.** If `s` and `s'` are continuous homomorphisms to `N ⋊ G` with the same image in
`N' ⋊ G'`, then `s' γ = c γ * s γ` for a unique crossed cocycle `c` with values in the kernel of
`N → N'`, and `c` is continuous. -/
theorem existsUnique_crossedCocycle_of_map_eq [TopologicalSpace Γ] [TopologicalSpace N]
    [IsTopologicalGroup N] [TopologicalSpace G] {s s' : Γ →* N ⋊[φ] G} (hs : Continuous s)
    (hs' : Continuous s') (hss' : ∀ γ, map f g h (s' γ) = map f g h (s γ)) :
    ∃! c : CrossedCocycle ((kerAction f g h).comp (rightHom.comp s)),
      Continuous c ∧ ∀ γ, s' γ = inl (c γ : N) * s γ := by
  let t : (map f g h).LiftThrough ((map f g h).comp s) := ⟨s', MonoidHom.ext hss'⟩
  obtain ⟨c, hc⟩ := (centralLiftEquiv h hg hf s).surjective t
  have hcs : (centralLiftEquiv h hg hf s c).val = s' := congrArg Subtype.val hc
  refine ⟨c, ⟨(continuous_centralLiftEquiv_iff h hg hf s hs c).1 (hcs ▸ hs'), fun γ ↦ ?_⟩,
    fun c' hc' ↦ (centralLiftEquiv h hg hf s).injective <| Subtype.ext <| MonoidHom.ext fun γ ↦ ?_⟩
  · rw [← hcs, coe_centralLiftEquiv_apply]
  · rw [coe_centralLiftEquiv_apply, ← hc'.2, hcs]

end SemidirectProduct
