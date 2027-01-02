/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction
import TauCeti.Algebra.Group.Subgroup.FiniteRange
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt

/-!
# The dual action on a based root pairing

The action on the root datum of a pinned dual group preserves the dual
base. Given a monoid action preserving the original base, `dualGaloisAction`
constructs the corresponding action on the dual base. Forgetting the
base recovers `RootPairing.dualGaloisAction` by `subtype_comp_dualGaloisAction`.

Dualization commutes with restriction along a homomorphism and with equivalences
of based root pairings (`coe_dualGaloisAction_of_autCongr`). It turns equivariant morphisms into
equivariant morphisms (`RootPairing.Base.dualGaloisAction_toHom_comp_flip`). Applying it
twice recovers the original action, so the dual action is trivial exactly
when the original one is. The two actions have the same kernel, and the dual
action has finite range if the original one has.

Automorphisms `g` of `P` and `g'` of `Q` are compatible with a morphism `f : P.Hom Q` when the
coweight map of `f` intertwines their actions on the coweights, for instance when it is equivariant
for actions of `Γ` (`RootPairing.Hom.coweightMap_comp_dualGaloisRepresentation_eq_iff`). Then `f`
also intertwines the permutations of the roots (`RootPairing.Hom.indexEquiv_indexEquiv`). If `f`
carries simple roots to simple roots, `g` preserves the base of `P` exactly when `g'` preserves that
of `Q` (`RootPairing.Hom.mem_basedAut_iff`).

See K. Buzzard and T. Gee, *The conjectural connections between automorphic
representations and Galois representations*, §2.1 (arXiv:1009.0785).
-/

public section

noncomputable section

namespace RootPairing.Base

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base) [Monoid Γ] (a : Γ →* b.basedAut)

/-- The action on the dual based root pairing. -/
def dualGaloisAction : Γ →* b.flip.basedAut :=
  b.basedAutFlip.toMonoidHom.comp a

@[simp]
theorem dualGaloisAction_apply (g : Γ) : b.dualGaloisAction a g = b.basedAutFlip (a g) :=
  (rfl)

/-- Forgetting the base gives the dual action on the underlying root pairing. -/
theorem subtype_comp_dualGaloisAction :
    b.flip.basedAut.subtype.comp (b.dualGaloisAction a) =
      RootPairing.dualGaloisAction (b.basedAut.subtype.comp a) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, dualGaloisAction_apply,
    coe_basedAutFlip_apply, RootPairing.dualGaloisAction_apply]

/-- Dualization commutes with restriction or inflation of the acting monoid. -/
@[simp]
theorem dualGaloisAction_comp {Δ : Type*} [Monoid Δ] (f : Δ →* Γ) :
    b.dualGaloisAction (a.comp f) = (b.dualGaloisAction a).comp f := (rfl)

/-- **Dualization is natural in the based root pairing.** If an equivalence `e : P ≃ Q` carries the
automorphism `a g` to `a' g`, then the inverse `P.flip ≃ Q.flip` of `e.flip` carries the dual of
`a g` to the dual of `a' g`. -/
theorem coe_dualGaloisAction_of_autCongr {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} {c : Q.Base}
    {a' : Γ →* c.basedAut} (e : P.Equiv Q) {g : Γ}
    (h : (a' g : Q.Aut) = e.autCongr (a g : P.Aut)) :
    (c.dualGaloisAction a' g : Q.flip.Aut) =
      (Equiv.symm Q.flip P.flip e.flip).autCongr (b.dualGaloisAction a g : P.flip.Aut) := by
  rw [dualGaloisAction_apply, dualGaloisAction_apply, coe_basedAutFlip_apply,
    coe_basedAutFlip_apply, h, Equiv.autFlip_autCongr]

/-- **Dualization is natural in morphisms of based root pairings.** If a morphism `f : P → Q`
intertwines the automorphisms `a g` and `a' g`, then `f.flip : Q.flip → P.flip` intertwines their
duals. -/
theorem dualGaloisAction_toHom_comp_flip {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} {c : Q.Base}
    {a' : Γ →* c.basedAut} {f : P.Hom Q} {g : Γ}
    (h : (a' g : Q.Aut).toHom.comp f = f.comp (a g : P.Aut).toHom) :
    (b.dualGaloisAction a g : P.flip.Aut).toHom.comp f.flip =
      f.flip.comp (c.dualGaloisAction a' g : Q.flip.Aut).toHom := by
  rw [dualGaloisAction_apply, dualGaloisAction_apply, coe_basedAutFlip_apply,
    coe_basedAutFlip_apply, Equiv.autFlip_toHom_comp_flip h]

/-- Dualizing the trivial based action gives the trivial action on the dual base. -/
@[simp]
theorem dualGaloisAction_one : b.dualGaloisAction (1 : Γ →* b.basedAut) = 1 :=
  MonoidHom.comp_one _

/-- Dualizing twice recovers the original based action. -/
@[simp]
theorem dualGaloisAction_dualGaloisAction : b.flip.dualGaloisAction (b.dualGaloisAction a) = a := by
  refine MonoidHom.ext fun g ↦ Subtype.ext ?_
  have h := DFunLike.congr_fun
    (RootPairing.dualGaloisAction_dualGaloisAction (b.basedAut.subtype.comp a)) g
  rw [← subtype_comp_dualGaloisAction, ← subtype_comp_dualGaloisAction] at h
  exact h

/-- The dual based action is trivial if and only if the original based action is trivial. -/
@[simp]
theorem dualGaloisAction_eq_one_iff : b.dualGaloisAction a = 1 ↔ a = 1 := by
  constructor
  · intro h
    exact (b.dualGaloisAction_dualGaloisAction a).symm.trans
      ((congrArg b.flip.dualGaloisAction h).trans b.flip.dualGaloisAction_one)
  · rintro rfl
    exact dualGaloisAction_one b

/-- The dual based action has the same kernel as the original based action. -/
@[simp]
theorem ker_dualGaloisAction {Γ : Type*} [Group Γ] (a : Γ →* b.basedAut) :
    (b.dualGaloisAction a).ker = a.ker :=
  MonoidHom.ker_mulEquiv_comp a b.basedAutFlip

/-- If the original based action has finite range, then so has the dual based action. -/
instance finite_range_dualGaloisAction {Γ : Type*} [Group Γ] (a : Γ →* b.basedAut)
    [Finite a.range] : Finite (b.dualGaloisAction a).range :=
  MonoidHom.finite_range_comp_of_right _ a

end RootPairing.Base

/-! ### Compatible automorphisms along a morphism -/

namespace RootPairing.Hom

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} (f : P.Hom Q)

/-- The coweight map intertwines the coweight representations at `γ` exactly when it intertwines the
actions on coweights of the two automorphisms by which `γ` acts. -/
theorem coweightMap_comp_dualGaloisRepresentation_eq_iff {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut}
    {μ' : Γ →* Q.Aut} {γ : Γ} :
    f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
        P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap ↔
      ∀ y, f.coweightMap ((μ' γ).coweightEquiv.symm y) =
        (μ γ).coweightEquiv.symm (f.coweightMap y) := by
  simp [LinearMap.ext_iff]

variable {g : P.Aut} {g' : Q.Aut}
  (hg : ∀ y, f.coweightMap (g'.coweightEquiv.symm y) = g.coweightEquiv.symm (f.coweightMap y))

include hg in
/-- If the coweight map intertwines automorphisms of the target and the source, the bijection of the
root indices intertwines their permutations of the roots. -/
theorem indexEquiv_indexEquiv (i : ι) :
    f.indexEquiv (g.indexEquiv i) = g'.indexEquiv (f.indexEquiv i) := by
  have hflip : f.flip.weightMap ∘ₗ (Equiv.autFlip Q g').weightMap =
      (Equiv.autFlip P g).weightMap ∘ₗ f.flip.weightMap := LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Equiv.weightEquiv_apply,
      ← Equiv.weightEquiv_apply, Equiv.weightEquiv_autFlip, Equiv.weightEquiv_autFlip,
      flip_weightMap]
    exact hg y
  have h := f.flip.indexEquiv_apply_of_weightMap_comp hflip (f.indexEquiv i)
  rw [Equiv.indexEquiv_autFlip, Equiv.indexEquiv_autFlip, flip_indexEquiv,
    _root_.Equiv.symm_apply_apply, _root_.Equiv.symm_apply_eq] at h
  exact h.symm

include hg in
/-- If the coweight map intertwines the automorphisms `g'` and `g`, and `f` carries simple roots to
simple roots, then `g` preserves the base of the source exactly when `g'` preserves that of the
target. -/
theorem mem_basedAut_iff [Nontrivial R] {b : P.Base} {c : Q.Base}
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) : g ∈ b.basedAut ↔ g' ∈ c.basedAut := by
  simp_rw [Base.mem_basedAut_iff_forall_mem_support, ← f.indexEquiv.forall_congr_right,
    ← f.indexEquiv_indexEquiv hg, f.indexEquiv_mem_support_iff hbase]

end RootPairing.Hom
