/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
public import TauCeti.GroupTheory.FreeGroup.WordTransport
public import TauCeti.GroupTheory.PresentedGroup

/-!
# Descent of automorphy factors from free words

A cocycle on a quotient of a free group is determined by its values on the generators.
The semidirect transport kernel gives the existence criterion, specializing to trivial
relator transport for presented groups and to transport squares for free abelian groups.
-/

public section

open TauCeti.AutomorphicBundles
open FreeGroup (expSumFinsupp expSumFinsupp_of isAbelianization_expSumFinsupp)

namespace TauCeti

variable {ι G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- An action 1-cocycle on `G` evaluated at `q w` equals `freeWordTransport` of its generators. -/
theorem AutomorphicBundles.AutomorphyFactor.apply_eq_freeWordTransport (C : AutomorphyFactor G X H)
    (q : FreeGroup ι →* G) {B : ι → X → H}
    (hgen : ∀ i x, C (q (FreeGroup.of i)) x = B i x) (w : FreeGroup ι) (x : X) :
    C (q w) x = freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => rw [hgen i x, freeWordTransport_of]
  | inv_of i =>
    have hi : ((MulAction.toPerm (q (FreeGroup.of i)))⁻¹ : Equiv.Perm X) x =
        (q (FreeGroup.of i))⁻¹ • x := by
      rw [← MulAction.toPermHom_apply, ← map_inv, MulAction.toPermHom_apply,
        MulAction.toPerm_apply]
    rw [map_inv, freeWordTransport_of_inv, hi, ← hgen, ← C.map_inv_smul, smul_inv_smul]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, C.map_mul, freeWordTransport_mul, ih₁, ih₂, FreeGroup.lift_toPerm_apply]

/-- Two words with the same image in `G` yield equal transport whenever a cocycle extends `B`. -/
theorem freeWordTransport_eq_of_eq_on_quotient (q : FreeGroup ι →* G) {B : ι → X → H}
    (C : AutomorphyFactor G X H) (hgen : ∀ i x, C (q (FreeGroup.of i)) x = B i x)
    {w₁ w₂ : FreeGroup ι} (hw : q w₁ = q w₂) (x : X) :
    freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w₁ x =
      freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w₂ x := by
  rw [← C.apply_eq_freeWordTransport q hgen w₁ x, hw,
    C.apply_eq_freeWordTransport q hgen w₂ x]

/-- Automorphy factors on a quotient of a free group agree if both extend the same
generator values. -/
theorem AutomorphicBundles.AutomorphyFactor.ext_of_surjective (q : FreeGroup ι →* G)
    (hq : Function.Surjective q) {B : ι → X → H} {C C' : AutomorphyFactor G X H}
    (h : ∀ i x, C (q (FreeGroup.of i)) x = B i x)
    (h' : ∀ i x, C' (q (FreeGroup.of i)) x = B i x) : C = C' := by
  apply AutomorphyFactor.ext
  intro g x
  obtain ⟨w, rfl⟩ := hq g
  rw [C.apply_eq_freeWordTransport q h w x, C'.apply_eq_freeWordTransport q h' w x]

/-- An action 1-cocycle on a quotient `G` of `FreeGroup ι` extending `B` exists uniquely iff
`q.ker ≤ (generatorSemidirectHom T B).ker`, where `T i = toPerm (q (of i))`. -/
theorem existsUnique_automorphyFactor_iff_of_surjective (q : FreeGroup ι →* G)
    (hq : Function.Surjective q) (B : ι → X → H) :
    (∃! C : AutomorphyFactor G X H, ∀ i x, C (q (FreeGroup.of i)) x = B i x) ↔
      q.ker ≤ (generatorSemidirectHom (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B).ker := by
  let T : ι → Equiv.Perm X := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  refine ⟨fun ⟨C, hgen, _⟩ r hr ↦ ?_, fun hker ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hr
    exact (mem_ker_generatorSemidirectHom_iff T B r).mpr
      ⟨Equiv.ext fun x ↦ by simp [T, FreeGroup.lift_toPerm_apply, hr], fun x ↦ by
        rw [← C.apply_eq_freeWordTransport q hgen r x, hr, C.map_one]⟩
  · let ψ := q.liftOfSurjective hq ⟨generatorSemidirectHom T B, hker⟩
    have hψ (w : FreeGroup ι) : ψ (q w) = generatorSemidirectHom T B w :=
      q.liftOfRightInverse_comp_apply _ _ _ w
    have hlift (w : FreeGroup ι) (x : X) : FreeGroup.lift T w x = q w • x :=
      FreeGroup.lift_toPerm_apply q w x
    have hword (w : FreeGroup ι) (x : X) :
        (ψ (q w)).left (q w • x) = freeWordTransport T B w x := by
      rw [hψ, freeWordTransport_def, hlift]
    let C : AutomorphyFactor G X H :=
      ⟨fun g x ↦ (ψ g).left (g • x), fun x ↦ by simp, fun g₁ g₂ x ↦ by
        rcases hq g₁ with ⟨w₁, rfl⟩; rcases hq g₂ with ⟨w₂, rfl⟩
        simp only [← map_mul, hword, freeWordTransport_mul, hlift]⟩
    have hgen : ∀ i x, C (q (FreeGroup.of i)) x = B i x := by
      intro i x
      simp only [C, AutomorphyFactor.coe_mk, hword, freeWordTransport_of]
    exact ⟨C, hgen, fun _ h ↦ AutomorphyFactor.ext_of_surjective q hq h hgen⟩

/-- An action 1-cocycle on `PresentedGroup rels` extending generator values exists uniquely iff
every relator word has trivial transport. -/
theorem existsUnique_automorphyFactor_presentedGroup_iff {rels : Set (FreeGroup ι)}
    [MulAction (PresentedGroup rels) X] (B : ι → X → H) :
    (∃! C : AutomorphyFactor (PresentedGroup rels) X H, ∀ i x, C (PresentedGroup.of i) x = B i x) ↔
      ∀ r ∈ rels, ∀ x : X, freeWordTransport
        (fun i ↦ MulAction.toPerm (PresentedGroup.of (rels := rels) i)) B r x = 1 := by
  let q := PresentedGroup.mk rels
  let T : ι → Equiv.Perm X := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  have hker : q.ker = Subgroup.normalClosure rels := QuotientGroup.ker_mk' _
  simp_rw [PresentedGroup.of_eq_mk_of]
  rw [existsUnique_automorphyFactor_iff_of_surjective q QuotientGroup.mk_surjective B, hker]
  refine ⟨fun h r hr x ↦ ((mem_ker_generatorSemidirectHom_iff T B r).mp
      (h (Subgroup.subset_normalClosure hr))).2 x, fun h ↦ Subgroup.normalClosure_le_normal
      fun r hr ↦ (mem_ker_generatorSemidirectHom_iff T B r).mpr ⟨?_, h r hr⟩⟩
  apply Equiv.ext
  intro x
  simp only [T, FreeGroup.lift_toPerm_apply, Equiv.Perm.one_apply, q]
  rw [PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hr), one_smul]

/-- The commuting squares characterize cocycles on any abelianization of a free group. -/
theorem existsUnique_automorphyFactor_iff_of_isAbelianization (q : FreeGroup ι →* G)
    (hq : Group.IsAbelianization q) (B : ι → X → H) :
    (∃! C : AutomorphyFactor G X H, ∀ i x, C (q (FreeGroup.of i)) x = B i x) ↔
      ∀ i j x, TransportSquare (B i x) (B j x)
        (B j (q (FreeGroup.of i) • x)) (B i (q (FreeGroup.of j) • x)) :=
  (existsUnique_automorphyFactor_iff_of_surjective q hq.surjective B).trans
    (ker_le_ker_generatorSemidirectHom_iff_of_ker_eq_commutator (X := X) q hq.ker_eq B)

/-- An action 1-cocycle for `Multiplicative (ι →₀ ℤ)` extending generator values `B` exists uniquely
iff `B` satisfies the commuting square relations. -/
theorem existsUnique_automorphyFactor_finsupp_iff [MulAction (Multiplicative (ι →₀ ℤ)) X]
    (B : ι → X → H) :
    (∃! C : AutomorphyFactor (Multiplicative (ι →₀ ℤ)) X H,
        ∀ i x, C (.ofAdd (Finsupp.single i 1)) x = B i x) ↔
      ∀ i j x, TransportSquare (B i x) (B j x)
        (B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • x))
        (B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • x)) := by
  simpa only [expSumFinsupp_of] using
    existsUnique_automorphyFactor_iff_of_isAbelianization expSumFinsupp
      isAbelianization_expSumFinsupp B

/-- In finite rank, the commuting squares characterize cocycles on integer tuples. -/
theorem existsUnique_automorphyFactor_pi_iff [Finite ι] [DecidableEq ι]
    [MulAction (Multiplicative (ι → ℤ)) X] (B : ι → X → H) :
    (∃! C : AutomorphyFactor (Multiplicative (ι → ℤ)) X H,
        ∀ i x, C (.ofAdd (Pi.single i 1)) x = B i x) ↔
      ∀ i j x, TransportSquare (B i x) (B j x)
        (B j (Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ) • x))
        (B i (Multiplicative.ofAdd (Pi.single j 1 : ι → ℤ) • x)) := by
  simpa only [FreeGroup.expSum_of] using
    existsUnique_automorphyFactor_iff_of_isAbelianization FreeGroup.expSum
      FreeGroup.isAbelianization_expSum B

end TauCeti
