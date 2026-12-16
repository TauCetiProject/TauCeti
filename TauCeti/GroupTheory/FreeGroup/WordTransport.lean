/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.Group.Action.TransportSquare
public import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.Algebra.Group.Action.End
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

/-!
# Group-valued transport along free words

Transport along words in a family of permutations factors through
`(X → H) ⋊[mulAutArrow] Equiv.Perm X`. Its kernel detects trivial transport
and is controlled by the transport square for commuting generator permutations.
-/

public section

open MulAction

namespace TauCeti

section FreeWord

variable {ι X H : Type*} [Group H] (T : ι → Equiv.Perm X) (B : ι → X → H)

/-- The semidirect-product homomorphism encoding transport along words in `FreeGroup ι`. -/
noncomputable def generatorSemidirectHom :
    FreeGroup ι →* (X → H) ⋊[mulAutArrow] Equiv.Perm X :=
  FreeGroup.lift fun i ↦ ⟨fun b ↦ B i ((T i)⁻¹ b), T i⟩

@[simp]
theorem generatorSemidirectHom_of (i : ι) :
    generatorSemidirectHom T B (FreeGroup.of i) = ⟨fun b ↦ B i ((T i)⁻¹ b), T i⟩ := by
  simp [generatorSemidirectHom]

@[simp] theorem generatorSemidirectHom_right (w : FreeGroup ι) :
    (generatorSemidirectHom T B w).right = FreeGroup.lift T w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp (generatorSemidirectHom T B))
      (FreeGroup.lift T) fun i ↦ by simp) w

/-- Transport along a free-group word `w`, starting at `x`. -/
noncomputable def freeWordTransport (w : FreeGroup ι) (x : X) : H :=
  (generatorSemidirectHom T B w).left (FreeGroup.lift T w x)

/-- Word transport reads the left coordinate of the semidirect product at the endpoint. -/
theorem freeWordTransport_def (w : FreeGroup ι) (x : X) :
    freeWordTransport T B w x = (generatorSemidirectHom T B w).left (FreeGroup.lift T w x) := by
  rw [freeWordTransport]

@[simp] theorem freeWordTransport_one (x : X) : freeWordTransport T B 1 x = 1 := by
  simp [freeWordTransport_def]

@[simp]
theorem freeWordTransport_of (i : ι) (x : X) :
    freeWordTransport T B (FreeGroup.of i) x = B i x := by
  rw [freeWordTransport_def, generatorSemidirectHom_of, FreeGroup.lift_apply_of]
  simp

@[simp]
theorem freeWordTransport_of_inv (i : ι) (x : X) :
    freeWordTransport T B (FreeGroup.of i)⁻¹ x = (B i ((T i)⁻¹ x))⁻¹ := by
  rw [freeWordTransport_def, map_inv, map_inv, generatorSemidirectHom_of,
    FreeGroup.lift_apply_of, SemidirectProduct.inv_left,
    mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def, inv_inv, Pi.inv_apply]
  simp

/-- Concatenation rule for free-group word transport. -/
theorem freeWordTransport_mul (w₁ w₂ : FreeGroup ι) (x : X) :
    freeWordTransport T B (w₁ * w₂) x =
      freeWordTransport T B w₁ (FreeGroup.lift T w₂ x) * freeWordTransport T B w₂ x := by
  simp only [freeWordTransport_def, map_mul, SemidirectProduct.mul_left, Pi.mul_apply,
    mulAutArrow_apply_apply_eq_apply_inv_smul, generatorSemidirectHom_right, Equiv.Perm.smul_def,
    Equiv.Perm.mul_apply]
  simp

/-- Inversion rule for free-group word transport. -/
theorem freeWordTransport_inv (w : FreeGroup ι) (x : X) :
    freeWordTransport T B w⁻¹ x = (freeWordTransport T B w ((FreeGroup.lift T w)⁻¹ x))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := freeWordTransport_mul T B w w⁻¹ x
  rw [mul_inv_cancel, freeWordTransport_one, map_inv] at h
  exact h.symm

end FreeWord

variable {ι X H : Type*} [Group H]

/-- A word lies in the semidirect transport kernel exactly when its permutation and
transport are both trivial. -/
theorem mem_ker_generatorSemidirectHom_iff (T : ι → Equiv.Perm X) (B : ι → X → H)
    (r : FreeGroup ι) :
    r ∈ (generatorSemidirectHom T B).ker ↔
      FreeGroup.lift T r = 1 ∧ ∀ x : X, freeWordTransport T B r x = 1 := by
  rw [MonoidHom.mem_ker, SemidirectProduct.ext_iff]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hT, hB⟩ ↦ ⟨funext fun x ↦ ?_, ?_⟩⟩
  · have hT := (generatorSemidirectHom_right T B r).symm.trans hr
    exact ⟨hT, fun x ↦ by simp [freeWordTransport_def, hT, hl]⟩
  · simpa [freeWordTransport_def, hT] using hB x
  · exact (generatorSemidirectHom_right T B r).trans hT

/-- For commuting generator permutations `T`, the commutator subgroup of `FreeGroup ι` lies in
the kernel of `generatorSemidirectHom T B` iff `B` satisfies the commuting transport square
condition for all generator pairs. -/
theorem commutator_le_ker_generatorSemidirectHom_iff
    (T : ι → Equiv.Perm X) (hT : ∀ i j, T i * T j = T j * T i)
    (B : ι → X → H) :
    commutator (FreeGroup ι) ≤ (generatorSemidirectHom T B).ker ↔
      ∀ i j x, TimeSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)) := by
  simp_rw [timeSquare_iff]
  let φ := generatorSemidirectHom T B
  refine ⟨fun h i j x ↦ ?_, fun hB ↦ FreeGroup.commutator_le_ker_of_commute φ fun i j ↦ ?_⟩
  · have hmem : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈ φ.ker :=
      h (commutator_eq_closure (FreeGroup ι) ▸ Subgroup.subset_closure ⟨_, _, rfl⟩)
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hmem
    have hleft := congrArg (fun p : (X → H) ⋊[mulAutArrow] Equiv.Perm X ↦ p.left (T i (T j x))) hmem
    simp only [φ, generatorSemidirectHom_of, SemidirectProduct.mul_left,
      Pi.mul_apply, mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def] at hleft
    have hTx : T i (T j x) = T j (T i x) := congrArg (fun p : Equiv.Perm X ↦ p x) (hT i j)
    conv at hleft =>
      rhs
      rw [hTx]
    simpa using hleft.symm
  · ext x
    · simp only [φ, generatorSemidirectHom_of, SemidirectProduct.mul_left,
        Pi.mul_apply, mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def]
      have hcomm : (T j)⁻¹ ((T i)⁻¹ x) = (T i)⁻¹ ((T j)⁻¹ x) := by
        simpa [mul_inv_rev] using congrArg (fun p : Equiv.Perm X ↦ (p⁻¹ : Equiv.Perm X) x) (hT i j)
      have hsq := hB i j ((T j)⁻¹ ((T i)⁻¹ x))
      have hid : T i ((T j)⁻¹ ((T i)⁻¹ x)) = (T j)⁻¹ x := by
        rw [hcomm]
        simp
      rw [hid] at hsq
      rw [← hcomm]
      simpa using hsq.symm
    · exact congrArg (· x) (hT i j)

/-- For a quotient by the commutator subgroup, the semidirect transport kernel contains the
quotient kernel exactly when the generator transport squares hold. -/
theorem ker_le_generatorSemidirectHom_iff_of_ker_eq_commutator {G : Type*} [Group G]
    [MulAction G X] (q : FreeGroup ι →* G) (hker : q.ker = commutator (FreeGroup ι))
    (B : ι → X → H) :
    q.ker ≤ (generatorSemidirectHom (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B).ker ↔
      ∀ i j x, TimeSquare (B i x) (B j x)
        (B j (q (FreeGroup.of i) • x)) (B i (q (FreeGroup.of j) • x)) := by
  let T (i : ι) : Equiv.Perm X := MulAction.toPerm (q (FreeGroup.of i))
  have hT (i j : ι) : T i * T j = T j * T i := by
    have hc : Commute (q (FreeGroup.of i)) (q (FreeGroup.of j)) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement, ← MonoidHom.mem_ker, hker, commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)
    simpa only [T, MulAction.toPermHom_apply] using (hc.map (MulAction.toPermHom G X)).eq
  rw [hker]
  simpa only [T, MulAction.toPerm_apply] using commutator_le_ker_generatorSemidirectHom_iff T hT B

end TauCeti
