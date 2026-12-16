/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The faithful quotient of a group action

The quotient of a group by the kernel of its permutation action acts faithfully on the same
space. The action and its faithful quotient have exactly the same orbits. This is the algebraic
part of effective reduction of a connected finite smooth action chart: in that setting the
kernel of the action is also its ineffective germ kernel. For arbitrary actions, faithfulness
need not imply effectiveness of every local germ.

The quotient action uses Mathlib's `QuotientGroup.kerLift` and `MulAction.compHom`. We also record
`MulAction.orderOf_toPerm` (for a faithful action, an element has the same order as its induced
permutation), `MulAction.mem_ker_toPermHom_iff` (the action kernel consists of the elements fixing
every point) and `FaithfulSMul.eq_of_smul_eq_smul_of_injective`, showing that two maps into a
faithfully acting type that are compatible with the same injective map are equal. When every
point has the same stabilizer `S`, as on the points of a fixed orbit type, `S` is the kernel of
the action (`TauCeti.ker_toPermHom_eq_of_forall_stabilizer_eq`) and the faithful quotient acts
freely (`TauCeti.isCancelSMul_quotientKerToPermHom_of_forall_stabilizer_eq`).

The faithful quotient acts freely exactly when every stabilizer is the action kernel
(`TauCeti.isCancelSMul_quotientKerToPermHom_iff`), as happens when all points have the same
stabilizer (`TauCeti.stabilizer_eq_ker_toPermHom_of_forall_stabilizer_eq`). Such actions, for
instance that of the normalizer `N(K)` of a subgroup `K` on the points whose stabilizer is exactly
`K`, have the orbits of a free action.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Chapter 1.
-/

public section

namespace TauCeti

open _root_.MulAction

variable (G X : Type*) [Group G] [MulAction G X]

/-- The quotient by the permutation-action kernel acts on the original space. -/
instance instMulActionQuotientKerToPermHom :
    MulAction (G ⧸ (toPermHom G X).ker) X :=
  MulAction.compHom X (QuotientGroup.kerLift (toPermHom G X))

/-- A coset represented by `g` acts in exactly the same way as `g`. -/
@[simp]
theorem quotientKerToPermHom_mk_smul (g : G) (x : X) :
    (QuotientGroup.mk g : G ⧸ (toPermHom G X).ker) • x = g • x := (rfl)

/-- Dividing by the full action kernel makes the action faithful. -/
instance instFaithfulSMulQuotientKerToPermHom :
    FaithfulSMul (G ⧸ (toPermHom G X).ker) X where
  eq_of_smul_eq_smul h :=
    QuotientGroup.kerLift_injective (toPermHom G X) (Equiv.ext h)

/-- A faithful action has trivial permutation-action kernel. -/
@[simp]
theorem _root_.MulAction.ker_toPermHom_eq_bot [FaithfulSMul G X] : (toPermHom G X).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr toPerm_injective

/-- For a faithful group action, every element has the same order as its induced permutation. -/
@[simp]
theorem _root_.MulAction.orderOf_toPerm [FaithfulSMul G X] (g : G) :
    orderOf (toPerm (α := G) (β := X) g) = orderOf g :=
  orderOf_injective (toPermHom G X) toPerm_injective g

/-- Two maps `φ ψ : Γ' → Γ` into a type acting faithfully on `Ω` that are both compatible with
the same injective map `j : Ω → Ω'` are equal. -/
theorem _root_.FaithfulSMul.eq_of_smul_eq_smul_of_injective {Γ Γ' Ω Ω' : Type*} [SMul Γ Ω]
    [FaithfulSMul Γ Ω] [SMul Γ' Ω'] {j : Ω → Ω'} (hj : Function.Injective j) {φ ψ : Γ' → Γ}
    (hφ : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x)
    (hψ : ∀ (g : Γ') (x : Ω), j (ψ g • x) = g • j x) : φ = ψ :=
  funext fun g ↦ FaithfulSMul.eq_of_smul_eq_smul fun x ↦ hj ((hφ g x).trans (hψ g x).symm)

/-- The action kernel is the intersection of all point stabilizers. -/
theorem ker_toPermHom_eq_iInf_stabilizer : (toPermHom G X).ker = ⨅ x : X, stabilizer G x := by
  ext
  simp [Equiv.ext_iff]

variable {G X} in
/-- An element lies in the action kernel exactly when it fixes every point. -/
theorem _root_.MulAction.mem_ker_toPermHom_iff {g : G} :
    g ∈ (toPermHom G X).ker ↔ ∀ x : X, g • x = x := by
  simp [Equiv.ext_iff]

variable {G X} in
/-- **The kernel of an action with a common stabilizer.** If every point of a nonempty `X` has
the same stabilizer `S`, then `S` is the kernel of the action. -/
theorem ker_toPermHom_eq_of_forall_stabilizer_eq [Nonempty X] {S : Subgroup G}
    (hS : ∀ x : X, stabilizer G x = S) : (toPermHom G X).ker = S := by
  simp only [ker_toPermHom_eq_iInf_stabilizer, hS, iInf_const]

variable {G X} in
/-- **The faithful quotient of an action with a common stabilizer is free.** If every point has
the same stabilizer `S`, then `S` acts trivially, and the faithful quotient `G ⧸ ker`, which is
`G ⧸ S` when `X` is nonempty (`TauCeti.ker_toPermHom_eq_of_forall_stabilizer_eq`), acts freely. -/
theorem isCancelSMul_quotientKerToPermHom_of_forall_stabilizer_eq {S : Subgroup G}
    (hS : ∀ x : X, stabilizer G x = S) : IsCancelSMul (G ⧸ (toPermHom G X).ker) X := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun q x hq ↦ ?_
  induction q using QuotientGroup.induction_on with | H g =>
  rw [quotientKerToPermHom_mk_smul] at hq
  rw [QuotientGroup.eq_one_iff, MulAction.mem_ker_toPermHom_iff]
  intro y
  rw [← mem_stabilizer_iff, hS y, ← hS x]
  exact hq

/-- Dividing out the action kernel does not change the orbit relation. -/
theorem orbitRel_quotientKerToPermHom_iff (x y : X) :
    orbitRel (G ⧸ (toPermHom G X).ker) X x y ↔ orbitRel G X x y := by
  simp only [orbitRel_apply, mem_orbit_iff, QuotientGroup.mk_surjective.exists,
    quotientKerToPermHom_mk_smul]

variable {G X} in
/-- Two points lie in the same `G`-orbit exactly when one is a translate of the other by an
element of the faithful quotient `G ⧸ K`, for the action kernel `K`. -/
theorem quotientMk_eq_quotientMk_iff_exists_quotientKerToPermHom_smul_eq {x y : X} :
    Quotient.mk (orbitRel G X) x = Quotient.mk _ y ↔ ∃ q : G ⧸ (toPermHom G X).ker, q • x = y := by
  rw [Quotient.eq, ← orbitRel_quotientKerToPermHom_iff, Setoid.comm', orbitRel_apply, mem_orbit_iff]

variable {G X} in
/-- If all points have the same stabilizer, then that stabilizer is the action kernel: the kernel
is the intersection of the stabilizers. -/
theorem stabilizer_eq_ker_toPermHom_of_forall_stabilizer_eq
    (h : ∀ x y : X, stabilizer G x = stabilizer G y) (x : X) :
    stabilizer G x = (toPermHom G X).ker := by
  rw [ker_toPermHom_eq_iInf_stabilizer]
  exact le_antisymm (le_iInf fun y ↦ (h x y).le) (iInf_le _ x)

variable {G X} in
/-- **The faithful quotient acts freely exactly when every stabilizer is the action kernel.** The
stabilizer of `x` in `G ⧸ K`, for the kernel `K` of the action, is the image of the stabilizer of
`x` in `G`, which always contains `K`. -/
theorem isCancelSMul_quotientKerToPermHom_iff :
    IsCancelSMul (G ⧸ (toPermHom G X).ker) X ↔ ∀ x : X, stabilizer G x = (toPermHom G X).ker := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  refine ⟨fun h x ↦ le_antisymm (fun g hg ↦ ?_) fun g hg ↦ ?_, fun h q x hq ↦ ?_⟩
  · exact (QuotientGroup.eq_one_iff g).1 (h _ x (mem_stabilizer_iff.1 hg))
  · exact mem_stabilizer_iff.2 (mem_ker_toPermHom_iff.1 hg x)
  · induction q using QuotientGroup.induction_on with | H g =>
    exact (QuotientGroup.eq_one_iff g).2 ((h x).le (mem_stabilizer_iff.2 hq))

/-- The projection onto the faithful quotient restricts to a homomorphism of stabilizers. -/
def effectiveStabilizerMap (x : X) :
    stabilizer G x →* stabilizer (G ⧸ (toPermHom G X).ker) x :=
  (QuotientGroup.mk' _).stabilizerMap x (quotientKerToPermHom_mk_smul G X · x)

@[simp]
theorem effectiveStabilizerMap_apply (x : X) (g : stabilizer G x) :
    (effectiveStabilizerMap G X x g : G ⧸ (toPermHom G X).ker) = QuotientGroup.mk (g : G) :=
  (QuotientGroup.mk' _).stabilizerMap_apply x (quotientKerToPermHom_mk_smul G X · x) g

/-- Every stabilizer element of the faithful quotient lifts to an original stabilizer element. -/
theorem effectiveStabilizerMap_surjective (x : X) :
    Function.Surjective (effectiveStabilizerMap G X x) :=
  (QuotientGroup.mk' _).stabilizerMap_surjective (QuotientGroup.mk'_surjective _) x
    (quotientKerToPermHom_mk_smul G X · x)

/-- The stabilizer projection kills exactly the elements in the original action kernel. -/
@[simp]
theorem ker_effectiveStabilizerMap (x : X) :
    (effectiveStabilizerMap G X x).ker = (toPermHom G X).ker.subgroupOf (stabilizer G x) := by
  simpa only [effectiveStabilizerMap, QuotientGroup.ker_mk'] using
    (QuotientGroup.mk' (toPermHom G X).ker).ker_stabilizerMap x
      (quotientKerToPermHom_mk_smul G X · x)

/-- Isotropy of the faithful quotient is the original stabilizer modulo the action kernel. -/
noncomputable def effectiveStabilizerEquiv (x : X) :
    stabilizer G x ⧸ (toPermHom G X).ker.subgroupOf (stabilizer G x) ≃*
      stabilizer (G ⧸ (toPermHom G X).ker) x :=
  QuotientGroup.liftEquiv _ (effectiveStabilizerMap_surjective G X x)
    (ker_effectiveStabilizerMap G X x).symm

@[simp]
theorem effectiveStabilizerEquiv_mk (x : X) (g : stabilizer G x) :
    effectiveStabilizerEquiv G X x (QuotientGroup.mk g) = effectiveStabilizerMap G X x g :=
  QuotientGroup.liftEquiv_mk _ _ _ g

/-- The orbit spaces of an action and its faithful quotient are canonically equivalent. -/
def effectiveOrbitEquiv :
    orbitRel.Quotient G X ≃ orbitRel.Quotient (G ⧸ (toPermHom G X).ker) X :=
  Quotient.congrRight fun x y ↦ (orbitRel_quotientKerToPermHom_iff G X x y).symm

@[simp]
theorem effectiveOrbitEquiv_mk (x : X) :
    effectiveOrbitEquiv G X (Quotient.mk _ x) = Quotient.mk _ x := (rfl)

@[simp]
theorem effectiveOrbitEquiv_symm_mk (x : X) :
    (effectiveOrbitEquiv G X).symm (Quotient.mk _ x) = Quotient.mk _ x := (rfl)

end TauCeti
