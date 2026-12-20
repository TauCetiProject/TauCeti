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
# Units acting trivially on a subquotient

Fix two submodules `V` and `W` of a ring. If a group of units preserves `W` under
conjugation, its elements that fix `V` modulo `W` form a subgroup. This subgroup is
normal when the group also preserves `V`.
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

private theorem conjLinear_eq_smul (g : Eˣ) (x : E) :
    Units.conjLinear R g x = ConjAct.toConjAct.toMonoidHom g • x := by
  rw [Units.conjLinear_apply]
  rfl

namespace Submodule

/-- The subgroup of units whose conjugation action preserves a subspace. -/
def spaceStabilizer (D : Submodule R E) : Subgroup Eˣ :=
  (MulAction.stabilizer (ConjAct Eˣ) D).comap ConjAct.toConjAct.toMonoidHom

theorem spaceStabilizer_eq_comap (D : Submodule R E) :
    D.spaceStabilizer =
      (MulAction.stabilizer (ConjAct Eˣ) D).comap ConjAct.toConjAct.toMonoidHom := (rfl)

@[simp] theorem mem_spaceStabilizer_iff :
    g ∈ D.spaceStabilizer ↔ (∀ y ∈ D, Units.conjLinear R g y ∈ D) ∧
      (∀ y ∈ D, Units.conjLinear R g⁻¹ y ∈ D) := by
  erw [spaceStabilizer_eq_comap, Subgroup.mem_comap, Submodule.stabilizer_coe,
    TauCeti.mem_stabilizer_set_iff_mapsTo]
  simp only [Set.MapsTo, SetLike.mem_coe, conjLinear_eq_smul, map_inv]
  -- Only the implicit binders of Set.MapsTo differ.
  exact Iff.rfl

end Submodule

namespace Subgroup

/-- The largest subspace of `M` that is invariant under conjugation by `P`. -/
def invariantCore (P : Subgroup Eˣ) (M : Submodule R E) : Submodule R E :=
  M.invariantCore ↥(P.map (ConjAct.toConjAct : Eˣ ≃* ConjAct Eˣ).toMonoidHom)

theorem invariantCore_def (P : Subgroup Eˣ) (M : Submodule R E) :
    invariantCore P M =
      M.invariantCore ↥(P.map (ConjAct.toConjAct : Eˣ ≃* ConjAct Eˣ).toMonoidHom) := (rfl)

@[simp] theorem mem_invariantCore {x : E} :
    x ∈ invariantCore P M ↔ ∀ p ∈ P, Units.conjLinear R p x ∈ M := by
  rw [invariantCore_def, Submodule.mem_invariantCore]
  simp only [Subgroup.smul_def, Subtype.forall, Subgroup.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, conjLinear_eq_smul]

theorem invariantCore_le (P : Subgroup Eˣ) (M : Submodule R E) :
    invariantCore P M ≤ M := by
  rw [invariantCore_def]
  exact M.invariantCore_le _

theorem le_spaceStabilizer_invariantCore (P : Subgroup Eˣ) (M : Submodule R E) :
    P ≤ (invariantCore P M).spaceStabilizer := by
  have h (p : Eˣ) (hp : p ∈ P) (x : E) (hx : x ∈ invariantCore P M) :
      Units.conjLinear R p x ∈ invariantCore P M := by
    rw [conjLinear_eq_smul]
    rw [invariantCore_def] at hx ⊢
    simpa only [Subgroup.smul_def] using Submodule.smul_mem_invariantCore
      (⟨_, Subgroup.mem_map_of_mem _ hp⟩ :
        ↥(P.map (ConjAct.toConjAct : Eˣ ≃* ConjAct Eˣ).toMonoidHom)) hx
  exact fun p hp ↦ Submodule.mem_spaceStabilizer_iff.mpr ⟨h p hp, h _ (P.inv_mem hp)⟩

/-- An invariant subspace contained in `M` lies in the invariant core of `M`. -/
theorem le_invariantCore (hd : D ≤ M) (hp : P ≤ D.spaceStabilizer) :
    D ≤ invariantCore P M := fun x hx ↦ mem_invariantCore.mpr fun _ h ↦
  hd ((Submodule.mem_spaceStabilizer_iff.mp (hp h)).1 x hx)

theorem le_invariantCore_iff (hp : P ≤ D.spaceStabilizer) :
    D ≤ invariantCore P M ↔ D ≤ M :=
  ⟨fun h ↦ h.trans (invariantCore_le P M), fun h ↦ le_invariantCore h hp⟩

end Subgroup

/-- Conjugation by a normalizing unit preserves the core of a subspace it preserves. -/
theorem Submodule.mem_spaceStabilizer_invariantCore (hn : g ∈ Subgroup.normalizer (P : Set Eˣ))
    (hg : g ∈ M.spaceStabilizer) : g ∈ (Subgroup.invariantCore P M).spaceStabilizer := by
  erw [Submodule.spaceStabilizer_eq_comap, Subgroup.mem_comap] at hg ⊢
  rw [Subgroup.invariantCore_def]
  exact Submodule.mem_stabilizer_invariantCore (G := ConjAct Eˣ) (g := ConjAct.toConjAct g)
    (M := M)
    (P.le_normalizer_map ConjAct.toConjAct.toMonoidHom (Subgroup.mem_map_of_mem _ hn)) hg
