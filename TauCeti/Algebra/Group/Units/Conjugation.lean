/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Algebra.Module.Submodule.GroupAction
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Conjugation kernels, stabilizers and invariant cores

Fix two submodules `V` and `W` of a ring. If a group of units preserves `W` under
conjugation, its elements that fix `V` modulo `W` form a subgroup. This subgroup is
normal when the group also preserves `V`.

`Submodule.conjStabilizer` is the subgroup of units that preserve a submodule
under conjugation. `Subgroup.conjInvariantCore` is the largest submodule of `M`
that is invariant under conjugation by `P`. A unit that normalizes `P` and
stabilizes `M` also stabilizes this core.
-/

public section

namespace Subgroup

variable {R A : Type*} [CommRing R] [Ring A] [Module R A] {H : Subgroup Aˣ}
  {V W : Submodule R A} {g : Aˣ}

/-- The subgroup of `H` that fixes each vector of `V` modulo `W`. -/
noncomputable def conjugationKernel (H : Subgroup Aˣ) (V W : Submodule R A)
    (hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * ↑(g⁻¹) ∈ W) : Subgroup Aˣ where
  carrier := {g | g ∈ H ∧ ∀ y ∈ V, g.val * y * ↑(g⁻¹) - y ∈ W}
  one_mem' := ⟨H.one_mem, fun y _ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    intro y hy
    have h := W.add_mem (hW a ha _ (hb' y hy)) (ha' y hy)
    simpa only [mul_sub, sub_mul, sub_add_sub_cancel, Units.conj_conj] using h
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.inv_mem ha, ?_⟩
    intro y hy
    have h := W.neg_mem (hW _ (H.inv_mem ha) _ (ha' y hy))
    simpa only [mul_sub, sub_mul, Units.conj_conj, inv_mul_cancel, inv_one, Units.val_one,
      one_mul, mul_one, neg_sub] using h

variable {hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * ↑(g⁻¹) ∈ W}

/-- Membership in the kernel is the conjugation condition on each vector. -/
@[simp] theorem mem_conjugationKernel_iff :
    g ∈ conjugationKernel H V W hW ↔ g ∈ H ∧ ∀ y ∈ V, g.val * y * ↑(g⁻¹) - y ∈ W := (Iff.rfl)

/-- The kernel of the conjugation action is contained in the acting subgroup. -/
theorem conjugationKernel_le : conjugationKernel H V W hW ≤ H :=
  fun _ h ↦ h.1

/-- The kernel is normal in `H` if `V` is invariant. -/
theorem le_normalizer_conjugationKernel (hV : ∀ g ∈ H, ∀ y ∈ V, g.val * y * ↑(g⁻¹) ∈ V) :
    H ≤ Subgroup.normalizer (conjugationKernel H V W hW : Set Aˣ) := by
  have hc {a b : Aˣ} (ha : a ∈ H) (hb : b ∈ conjugationKernel H V W hW) :
      a * b * a⁻¹ ∈ conjugationKernel H V W hW := by
    obtain ⟨hb, hk⟩ := mem_conjugationKernel_iff.mp hb
    refine ⟨H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha), ?_⟩
    intro y hy
    have h := hW a ha _ (hk _ (hV _ (H.inv_mem ha) _ hy))
    simpa only [mul_sub, sub_mul, Units.conj_conj, mul_inv_cancel, inv_one, Units.val_one,
      one_mul, mul_one, ← mul_assoc a b a⁻¹] using h
  exact Subgroup.le_normalizer_iff.mpr (fun _ ha _ hb ↦ hc ha hb)

end Subgroup

/-!
## Subspaces preserved by conjugation

The invariant core and the stabilizer of a subspace enter the opposite leaf argument in
G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over
local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

open scoped Pointwise

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]
  {P : Subgroup Eˣ} {D M : Submodule R E} {g : Eˣ}

namespace Submodule

/-- The subgroup of units whose conjugation action preserves a subspace. -/
def conjStabilizer (D : Submodule R E) : Subgroup Eˣ :=
  (MulAction.stabilizer (ConjAct Eˣ) D).comap ConjAct.toConjAct.toMonoidHom

theorem conjStabilizer_eq_comap (D : Submodule R E) :
    D.conjStabilizer =
      (MulAction.stabilizer (ConjAct Eˣ) D).comap ConjAct.toConjAct.toMonoidHom := (rfl)

theorem mem_conjStabilizer_iff_toConjAct :
    g ∈ D.conjStabilizer ↔ ConjAct.toConjAct g ∈ MulAction.stabilizer (ConjAct Eˣ) D :=
  Iff.rfl

/-- A unit stabilizes `D` iff conjugation by it and its inverse both map `D` into itself. -/
@[simp] theorem mem_conjStabilizer_iff :
    g ∈ D.conjStabilizer ↔ (∀ y ∈ D, Units.conjLinear R g y ∈ D) ∧
      (∀ y ∈ D, Units.conjLinear R g⁻¹ y ∈ D) := by
  rw [mem_conjStabilizer_iff_toConjAct, Submodule.stabilizer_coe,
    TauCeti.mem_stabilizer_set_iff_mapsTo]
  simp only [Set.MapsTo, SetLike.mem_coe, Units.conjLinear_eq_smul, ConjAct.toConjAct_inv]

end Submodule

namespace Subgroup

/-- The largest subspace of `M` that is invariant under conjugation by `P`. -/
def conjInvariantCore (P : Subgroup Eˣ) (M : Submodule R E) : Submodule R E :=
  M.invariantCore ↥(P.map (ConjAct.toConjAct : Eˣ ≃* ConjAct Eˣ).toMonoidHom)

theorem conjInvariantCore_def (P : Subgroup Eˣ) (M : Submodule R E) :
    conjInvariantCore P M =
      M.invariantCore ↥(P.map (ConjAct.toConjAct : Eˣ ≃* ConjAct Eˣ).toMonoidHom) := (rfl)

/-- An element lies in the core if and only if all its conjugates by `P` lie in `M`. -/
@[simp] theorem mem_conjInvariantCore {x : E} :
    x ∈ conjInvariantCore P M ↔ ∀ p ∈ P, Units.conjLinear R p x ∈ M := by
  rw [conjInvariantCore_def, Submodule.mem_invariantCore]
  simp only [Subgroup.smul_def, Subtype.forall, Subgroup.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Units.conjLinear_eq_smul, MulEquiv.coe_toMonoidHom]

/-- The invariant core lies in the original submodule. -/
theorem conjInvariantCore_le (P : Subgroup Eˣ) (M : Submodule R E) :
    conjInvariantCore P M ≤ M := by
  rw [conjInvariantCore_def]
  exact M.invariantCore_le _

/-- Every element of `P` stabilizes the invariant core of `M`. -/
theorem le_conjStabilizer_conjInvariantCore (P : Subgroup Eˣ) (M : Submodule R E) :
    P ≤ (conjInvariantCore P M).conjStabilizer := by
  have h (p : Eˣ) (hp : p ∈ P) (x : E) (hx : x ∈ conjInvariantCore P M) :
      Units.conjLinear R p x ∈ conjInvariantCore P M := by
    rw [Units.conjLinear_eq_smul]
    rw [conjInvariantCore_def] at hx ⊢
    simpa only [Subgroup.smul_def, MulEquiv.coe_toMonoidHom] using Submodule.smul_mem_invariantCore
      (⟨_, Subgroup.mem_map_of_mem _ hp⟩ :
        ↥(P.map (ConjAct.toConjAct : Eˣ ≃* ConjAct Eˣ).toMonoidHom)) hx
  exact fun p hp ↦ Submodule.mem_conjStabilizer_iff.mpr ⟨h p hp, h _ (P.inv_mem hp)⟩

/-- An invariant subspace contained in `M` lies in the invariant core of `M`. -/
theorem le_conjInvariantCore (hd : D ≤ M) (hp : P ≤ D.conjStabilizer) :
    D ≤ conjInvariantCore P M := fun x hx ↦ mem_conjInvariantCore.mpr fun _ h ↦
  hd ((Submodule.mem_conjStabilizer_iff.mp (hp h)).1 x hx)

/-- An invariant submodule lies in the core of `M` if and only if it lies in `M`. -/
theorem le_conjInvariantCore_iff (hp : P ≤ D.conjStabilizer) :
    D ≤ conjInvariantCore P M ↔ D ≤ M :=
  ⟨fun h ↦ h.trans (conjInvariantCore_le P M), fun h ↦ le_conjInvariantCore h hp⟩

/-- Taking the core for conjugation preserves inclusion. -/
theorem conjInvariantCore_mono (P : Subgroup Eˣ) :
    Monotone (conjInvariantCore P : Submodule R E → Submodule R E) := by
  intro A B h
  rw [conjInvariantCore_def, conjInvariantCore_def]
  exact Submodule.invariantCore_mono h

/-- The core equals the subspace exactly when the subgroup stabilizes it. -/
theorem conjInvariantCore_eq_self_iff :
    conjInvariantCore P M = M ↔ P ≤ M.conjStabilizer := by
  constructor
  · intro h
    rw [← h]
    exact le_conjStabilizer_conjInvariantCore P M
  · intro h
    exact le_antisymm (conjInvariantCore_le P M) (le_conjInvariantCore le_rfl h)

end Subgroup

/-- Conjugation by a normalizing unit preserves the core of a subspace it preserves. -/
theorem Submodule.mem_conjStabilizer_conjInvariantCore (hn : g ∈ Subgroup.normalizer (P : Set Eˣ))
    (hg : g ∈ M.conjStabilizer) : g ∈ (Subgroup.conjInvariantCore P M).conjStabilizer := by
  rw [Submodule.mem_conjStabilizer_iff_toConjAct] at hg ⊢
  rw [Subgroup.conjInvariantCore_def]
  exact Submodule.mem_stabilizer_invariantCore (G := ConjAct Eˣ) (g := ConjAct.toConjAct g)
    (M := M)
    (P.le_normalizer_map ConjAct.toConjAct.toMonoidHom (Subgroup.mem_map_of_mem _ hn)) hg
