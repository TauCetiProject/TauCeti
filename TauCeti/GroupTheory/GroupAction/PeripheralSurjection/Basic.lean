/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Algebra.Group.Hom.Lift

/-!
# Surjections nontrivial on a peripheral set

A surjection `φ : Γ →* G` that is nontrivial on a specified set `c` models the monodromy of
a connected cover ramified along the indicated peripheral loops. Changing the base path
acts by precomposition with inverse conjugation in `Γ`. Changing the marking is a right
action of `G` by inverse conjugation in the target. These actions commute.

An element `γ` of the source acts on `φ` by the same permutation of its values as the
target element `φ γ`. In particular the source preserves each target orbit. The stabilizer
in the product action consists of pairs `(γ, op g)` with `φ γ * g` central. For a centre-free
target this graph determines the surjection. In this case pullback from a quotient of the
source is bijective precisely when the action factors through the quotient.

The set `c` need not be conjugation invariant, since sending an element to the identity
already depends only on its conjugacy class.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §7.3, proof of Lemma 7.4.
-/

public section

namespace TauCeti

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- A surjective homomorphism nontrivial on every element of the peripheral set `c`. -/
@[ext]
structure PeripheralSurjection (c : Set Γ) (G : Type*) [Group G] where
  /-- The underlying group homomorphism. -/
  hom : Γ →* G
  /-- The image is the whole target. -/
  surjective : Function.Surjective hom
  /-- None of the prescribed elements lies in the kernel. -/
  map_ne_one : ∀ γ ∈ c, hom γ ≠ 1

namespace PeripheralSurjection

open ConjAct MulOpposite

variable {c : Set Γ} {G : Type*} [Group G]

/-- No surjection satisfies the peripheral condition if the set contains the identity. -/
theorem isEmpty_of_one_mem (hc : 1 ∈ c) : IsEmpty (PeripheralSurjection c G) :=
  ⟨fun φ ↦ φ.map_ne_one 1 hc (map_one _)⟩

/-- Changing the marking by `g` conjugates the values by `g⁻¹`. -/
instance : MulAction Gᵐᵒᵖ (PeripheralSurjection c G) where
  smul g φ :=
    { hom := toConjAct (unop g)⁻¹ • φ.hom
      surjective := (MulAut.conj (unop g)⁻¹).surjective.comp φ.surjective
      map_ne_one := fun γ hγ h ↦ φ.map_ne_one γ hγ <|
        (MulAut.conj (unop g)⁻¹).injective (h.trans (map_one _).symm) }
  one_smul φ := by
    apply PeripheralSurjection.ext
    -- Expose the action on homomorphisms while defining the marking action.
    change toConjAct (unop (1 : Gᵐᵒᵖ))⁻¹ • φ.hom = φ.hom
    simp
  mul_smul g h φ := by
    apply PeripheralSurjection.ext
    -- The opposite product and inverse both reverse the order.
    change toConjAct (unop (g * h))⁻¹ • φ.hom =
      toConjAct (unop g)⁻¹ • toConjAct (unop h)⁻¹ • φ.hom
    simp [mul_smul]

/-- The marking action on the underlying homomorphism. -/
@[simp]
theorem hom_op_smul (g : Gᵐᵒᵖ) (φ : PeripheralSurjection c G) :
    (g • φ).hom = toConjAct (unop g)⁻¹ • φ.hom := (rfl)

/-- On each value a change of marking acts by inverse conjugation. -/
@[simp↓] -- Evaluate before simplifying the underlying homomorphism.
theorem hom_op_smul_apply (g : Gᵐᵒᵖ) (φ : PeripheralSurjection c G) (γ : Γ) :
    (g • φ).hom γ = (unop g)⁻¹ * φ.hom γ * unop g := by
  rw [hom_op_smul, MonoidHom.conjAct_smul_def]
  simp

section Postcomp

variable {A : Type*} [CommMonoid A]

/-- Postcomposition with a homomorphism to a commutative monoid is independent of the
marking of a peripheral surjection. -/
def _root_.MonoidHom.compPeripheralSurjectionOrbit (f : G →* A) :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ (PeripheralSurjection c G) → (Γ →* A) :=
  Quotient.lift (fun φ ↦ f.comp φ.hom) fun _ ψ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
    ext γ
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hom_op_smul_apply]
    exact (isConj_iff_eq.mp (f.map_isConj (isConj_iff.mpr ⟨(unop g)⁻¹, by rw [inv_inv]⟩))).symm

/-- On a representative, postcomposition is ordinary composition of homomorphisms. -/
@[simp]
theorem _root_.MonoidHom.compPeripheralSurjectionOrbit_mk (f : G →* A)
    (φ : PeripheralSurjection c G) : f.compPeripheralSurjectionOrbit ⟦φ⟧ = f.comp φ.hom := (rfl)

end Postcomp

/-- The source acts through inner automorphisms. The `ConjAct` tag distinguishes this action
from the marking action even when the source itself is the opposite of the target. -/
instance : MulAction (ConjAct Γ) (PeripheralSurjection c G) where
  smul a φ :=
    { hom := MulAut.conj a.ofConjAct • φ.hom
      surjective := φ.surjective.comp (MulAut.conj a.ofConjAct).symm.surjective
      map_ne_one := by
        intro γ hγ
        rw [MonoidHom.conj_smul]
        exact fun h ↦ φ.map_ne_one γ hγ <|
          (MulAut.conj (φ.hom a.ofConjAct)⁻¹).injective (h.trans (map_one _).symm) }
  one_smul φ := by
    apply PeripheralSurjection.ext
    -- Expose the action by pullback before this instance is available.
    change MulAut.conj (ofConjAct (1 : ConjAct Γ)) • φ.hom = φ.hom
    simp
  mul_smul a b φ := by
    apply PeripheralSurjection.ext
    -- Both sides are pullbacks of the underlying homomorphism.
    change MulAut.conj (ofConjAct (a * b)) • φ.hom =
      MulAut.conj a.ofConjAct • MulAut.conj b.ofConjAct • φ.hom
    simp [mul_smul]

/-- The source acts by precomposition with inverse conjugation. -/
@[simp]
theorem hom_conjAct_smul (a : ConjAct Γ) (φ : PeripheralSurjection c G) :
    (a • φ).hom = MulAut.conj a.ofConjAct • φ.hom := (rfl)

/-- Moving the base path conjugates the source argument before evaluation. -/
@[simp↓] -- Evaluate before simplifying the underlying homomorphism.
theorem hom_conjAct_smul_apply (a : ConjAct Γ) (φ : PeripheralSurjection c G) (γ : Γ) :
    (a • φ).hom γ = φ.hom (a.ofConjAct⁻¹ * γ * a.ofConjAct) := by
  rw [hom_conjAct_smul, MonoidHom.mulAut_smul_apply, MulAut.conj_symm_apply]

instance : SMulCommClass (ConjAct Γ) Gᵐᵒᵖ (PeripheralSurjection c G) where
  smul_comm _ _ _ := by
    apply PeripheralSurjection.ext
    rw [hom_conjAct_smul, hom_op_smul, hom_op_smul, hom_conjAct_smul, smul_comm]

/-- The simultaneous action of the source and the opposite target. -/
instance : MulAction (Γ × Gᵐᵒᵖ) (PeripheralSurjection c G) :=
  let _ := MulAction.prodOfSMulCommClass (ConjAct Γ) Gᵐᵒᵖ (PeripheralSurjection c G)
  MulAction.compHom _ (toConjAct.toMonoidHom.prodMap (MonoidHom.id _))

/-- The product action changes the marking and then the base path. -/
@[simp]
theorem prod_smul (a : Γ × Gᵐᵒᵖ) (φ : PeripheralSurjection c G) :
    a • φ = toConjAct a.1 • a.2 • φ := (rfl)

/-- The joint action conjugates the source argument and then the resulting value. -/
@[simp↓] -- Evaluate before simplifying the underlying homomorphism.
theorem hom_prod_smul_apply (a : Γ × Gᵐᵒᵖ) (φ : PeripheralSurjection c G) (x : Γ) :
    (a • φ).hom x = (unop a.2)⁻¹ * φ.hom (a.1⁻¹ * x * a.1) * unop a.2 := by
  rw [prod_smul, hom_conjAct_smul_apply, hom_op_smul_apply, ofConjAct_toConjAct]

/-- Moving the base path by `γ` changes the marking by `φ(γ)`. -/
theorem toConjAct_smul (γ : Γ) (φ : PeripheralSurjection c G) :
    toConjAct γ • φ = op (φ.hom γ) • φ := by
  apply PeripheralSurjection.ext
  rw [hom_conjAct_smul, hom_op_smul, MonoidHom.conj_smul, MonoidHom.conjAct_smul_def]
  simp

/-- The source acts trivially on the set of marking orbits. -/
@[simp]
theorem orbit_mk_smul (a : ConjAct Γ) (φ : PeripheralSurjection c G) :
    ⟦a • φ⟧ = (⟦φ⟧ : MulAction.orbitRel.Quotient Gᵐᵒᵖ (PeripheralSurjection c G)) := by
  obtain ⟨γ, rfl⟩ := toConjAct.surjective a
  rw [toConjAct_smul, MulAction.orbitRel.Quotient.quotient_smul_eq]

/-- Marking orbits are exactly the conjugacy classes of the underlying homomorphisms. -/
theorem orbit_mk_eq_iff (φ ψ : PeripheralSurjection c G) :
    (⟦φ⟧ : MulAction.orbitRel.Quotient Gᵐᵒᵖ (PeripheralSurjection c G)) = ⟦ψ⟧ ↔
      φ.hom.conjugacyClass = ψ.hom.conjugacyClass := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
    MonoidHom.conjugacyClass_eq_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨(unop g)⁻¹, ?_⟩
    rw [hom_op_smul, MonoidHom.conjAct_smul_def, ofConjAct_toConjAct]
  · rintro ⟨g, hg⟩
    refine ⟨op g⁻¹, PeripheralSurjection.ext ?_⟩
    rw [hom_op_smul, unop_op, inv_inv, MonoidHom.conjAct_smul_def,
      ofConjAct_toConjAct, hg]

/-- The marking stabilizer consists exactly of central elements. -/
theorem op_smul_eq_self_iff (g : G) (φ : PeripheralSurjection c G) :
    op g • φ = φ ↔ g ∈ Subgroup.center G := by
  obtain ⟨γ, rfl⟩ := φ.surjective g
  rw [← toConjAct_smul, PeripheralSurjection.ext_iff, hom_conjAct_smul,
    ofConjAct_toConjAct, MonoidHom.conj_smul_eq_self_iff, Subgroup.mem_center_iff]
  rw [← φ.surjective.forall]
  exact forall_congr' fun x ↦ by rw [commute_iff_eq, eq_comm]

/-- For a centre-free target the source stabilizer is the kernel. -/
theorem toConjAct_smul_eq_self_iff (hG : Subgroup.center G = ⊥)
    (γ : Γ) (φ : PeripheralSurjection c G) :
    toConjAct γ • φ = φ ↔ γ ∈ φ.hom.ker := by
  rw [toConjAct_smul, op_smul_eq_self_iff, hG, Subgroup.mem_bot, MonoidHom.mem_ker]

/-- The right action of a centre-free target is free. -/
theorem isCancelSMul (hG : Subgroup.center G = ⊥) :
    IsCancelSMul Gᵐᵒᵖ (PeripheralSurjection c G) := by
  rw [isCancelSMul_iff_stabilizer_eq_bot]
  intro φ
  refine (Subgroup.eq_bot_iff_forall _).mpr ?_
  intro g hg
  rw [← op_unop g, MulAction.mem_stabilizer_iff, op_smul_eq_self_iff, hG, Subgroup.mem_bot] at hg
  exact unop_injective hg

/-- Stabilizer membership for the joint action, allowing an arbitrary target centre. -/
theorem mem_stabilizer_iff (φ : PeripheralSurjection c G) (γ : Γ) (g : G) :
    (γ, op g) ∈ MulAction.stabilizer (Γ × Gᵐᵒᵖ) φ ↔ φ.hom γ * g ∈ Subgroup.center G := by
  rw [MulAction.mem_stabilizer_iff, prod_smul, smul_comm, toConjAct_smul, ← mul_smul,
    ← op_mul, op_smul_eq_self_iff]

/-- For a centre-free target, the partner of `γ` in the stabilizer is unique. -/
theorem mem_stabilizer_iff_eq_inv (hG : Subgroup.center G = ⊥)
    (φ : PeripheralSurjection c G) (γ : Γ) (g : G) :
    (γ, op g) ∈ MulAction.stabilizer (Γ × Gᵐᵒᵖ) φ ↔ g = (φ.hom γ)⁻¹ := by
  rw [mem_stabilizer_iff, hG, Subgroup.mem_bot, mul_eq_one_iff_eq_inv, ← inv_eq_iff_eq_inv, eq_comm]

/-- The joint stabilizer determines the entire surjection to a centre-free group. -/
theorem stabilizer_injective (hG : Subgroup.center G = ⊥) :
    Function.Injective (MulAction.stabilizer (Γ × Gᵐᵒᵖ) :
      PeripheralSurjection c G → Subgroup (Γ × Gᵐᵒᵖ)) := by
  intro φ ψ he
  apply PeripheralSurjection.ext
  ext γ
  have hm := (mem_stabilizer_iff_eq_inv hG φ γ _).mpr rfl
  rw [he, mem_stabilizer_iff_eq_inv hG] at hm
  exact inv_injective hm

section Descent

variable (p : Γ →* Δ)

/-- Pulling a surjection back along a quotient preserves the peripheral condition and
commutes with changes of marking. -/
def pullback (hp : Function.Surjective p) :
    PeripheralSurjection (p '' c) G →[Gᵐᵒᵖ] PeripheralSurjection c G where
  toFun ψ :=
    { hom := ψ.hom.comp p
      surjective := ψ.surjective.comp hp
      map_ne_one := fun γ hγ ↦ ψ.map_ne_one (p γ) (Set.mem_image_of_mem p hγ) }
  map_smul' g ψ := by
    apply PeripheralSurjection.ext
    -- Expose composition with `p` here, since `hom_pullback` requires the completed map.
    change (g • ψ).hom.comp p = toConjAct (unop g)⁻¹ • ψ.hom.comp p
    rw [hom_op_smul, MonoidHom.conjAct_smul_def, MonoidHom.conjAct_smul_def,
      MonoidHom.comp_assoc]

variable (hp : Function.Surjective p)

/-- On homomorphisms the pullback is composition with the quotient map. -/
@[simp]
theorem hom_pullback (ψ : PeripheralSurjection (p '' c) G) :
    (pullback p hp ψ).hom = ψ.hom.comp p := (rfl)

/-- Evaluate first to expose actions on a pulled-back surjection. -/
@[simp↓]
theorem hom_pullback_apply (ψ : PeripheralSurjection (p '' c) G) (γ : Γ) :
    (pullback p hp ψ).hom γ = ψ.hom (p γ) := (rfl)

/-- Pullback intertwines the action of the source with the action of its quotient. -/
@[simp]
theorem pullback_toConjAct_smul (γ : Γ) (ψ : PeripheralSurjection (p '' c) G) :
    pullback p hp (toConjAct (p γ) • ψ) = toConjAct γ • pullback p hp ψ := by
  apply PeripheralSurjection.ext
  ext x
  simp

/-- A marking on the quotient is determined by its pullback. -/
theorem pullback_injective : Function.Injective (pullback (c := c) (G := G) p hp) :=
  fun _ _ he ↦ PeripheralSurjection.ext ((MonoidHom.cancel_right hp).mp (congrArg hom he))

/-- A peripheral surjection descends exactly when its kernel contains the quotient kernel. -/
theorem mem_range_pullback_iff (φ : PeripheralSurjection c G) :
    φ ∈ Set.range (pullback p hp) ↔ p.ker ≤ φ.hom.ker := by
  constructor
  · rintro ⟨ψ, rfl⟩ γ hγ
    simp [MonoidHom.mem_ker.mp hγ]
  · intro h
    obtain ⟨ψ, hψ, -⟩ := (MonoidHom.existsUnique_comp_eq_iff_ker_le φ.hom p hp).mpr h
    have hs : Function.Surjective ψ := by
      have hsurj := φ.surjective
      rw [← hψ] at hsurj
      exact Function.Surjective.of_comp hsurj
    have hc : ∀ δ ∈ p '' c, ψ δ ≠ 1 := by
      rintro _ ⟨γ, hγ, rfl⟩
      exact fun he ↦ φ.map_ne_one γ hγ ((DFunLike.congr_fun hψ γ).symm.trans he)
    refine ⟨⟨ψ, hs, hc⟩, PeripheralSurjection.ext ?_⟩
    rw [hom_pullback]
    exact hψ

/-- For a centre-free target, pullback identifies the two sets of surjections exactly when
the source action factors through the quotient. -/
theorem pullback_bijective_iff (hG : Subgroup.center G = ⊥) :
    Function.Bijective (pullback (c := c) (G := G) p hp) ↔
      ∀ γ ∈ p.ker, ∀ φ : PeripheralSurjection c G, toConjAct γ • φ = φ := by
  rw [Function.Bijective, and_iff_right (pullback_injective p hp)]
  simp only [toConjAct_smul_eq_self_iff hG]
  constructor
  · intro hs γ hγ φ
    exact (mem_range_pullback_iff p hp φ).mp (hs φ) hγ
  · intro h φ
    exact (mem_range_pullback_iff p hp φ).mpr fun γ hγ ↦ h γ hγ φ

end Descent

end PeripheralSurjection

end TauCeti
