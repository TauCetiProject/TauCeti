/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.Group.Action.TransportSquare
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Finsupp
public import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.Algebra.Group.Action.End

/-!
# Group-valued transport along free words

Transport along words in a family of permutations factors through
`(X → H) ⋊[mulAutArrow] Equiv.Perm X`. Two words have equal images there exactly when
they induce the same permutation and transport (`generatorSemidirectHom_eq_iff`). The kernel is
controlled by the transport square for commuting generator permutations, which therefore gives word
independence for words with the same displacement (`freeWordTransport_eq_of_commute`).
-/

public section

open MulAction
open FreeGroup (wordDisp ker_wordDisp)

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

@[simp]
theorem freeWordTransport_of_inv (i : ι) (x : X) :
    freeWordTransport T B (FreeGroup.of i)⁻¹ x = (B i ((T i)⁻¹ x))⁻¹ := by
  rw [freeWordTransport_inv, FreeGroup.lift_apply_of, freeWordTransport_of]

/-- Two words have the same image under `generatorSemidirectHom T B` exactly when they induce the
same permutation and the same transport from every point. -/
theorem generatorSemidirectHom_eq_iff (w₁ w₂ : FreeGroup ι) :
    generatorSemidirectHom T B w₁ = generatorSemidirectHom T B w₂ ↔
      FreeGroup.lift T w₁ = FreeGroup.lift T w₂ ∧
        ∀ x, freeWordTransport T B w₁ x = freeWordTransport T B w₂ x := by
  rw [SemidirectProduct.ext_iff, generatorSemidirectHom_right, generatorSemidirectHom_right]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨hr, fun x ↦ by rw [freeWordTransport_def, freeWordTransport_def, hl, hr]⟩,
    fun ⟨hr, hB⟩ ↦ ⟨funext fun y ↦ ?_, hr⟩⟩
  have h := hB ((FreeGroup.lift T w₁)⁻¹ y)
  rw [freeWordTransport_def, freeWordTransport_def, ← hr] at h
  simpa using h

end FreeWord

variable {ι X H : Type*} [Group H]

/-- A word lies in the semidirect transport kernel exactly when its permutation and
transport are both trivial. -/
theorem mem_ker_generatorSemidirectHom_iff (T : ι → Equiv.Perm X) (B : ι → X → H)
    (r : FreeGroup ι) :
    r ∈ (generatorSemidirectHom T B).ker ↔
      FreeGroup.lift T r = 1 ∧ ∀ x : X, freeWordTransport T B r x = 1 := by
  rw [MonoidHom.mem_ker, ← map_one (generatorSemidirectHom T B), generatorSemidirectHom_eq_iff,
    map_one]
  simp only [freeWordTransport_one]

/-- For commuting generator permutations `T`, the commutator subgroup of `FreeGroup ι` lies in
the kernel of `generatorSemidirectHom T B` iff `B` satisfies the commuting transport square
condition for all generator pairs. -/
theorem commutator_le_ker_generatorSemidirectHom_iff
    (T : ι → Equiv.Perm X) (hT : ∀ i j, Commute (T i) (T j))
    (B : ι → X → H) :
    commutator (FreeGroup ι) ≤ (generatorSemidirectHom T B).ker ↔
      ∀ i j x, TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)) := by
  let φ := generatorSemidirectHom T B
  -- Two generator images commute exactly when both orders of the two steps transport alike.
  have hcomm (i j : ι) : Commute (φ (.of i)) (φ (.of j)) ↔
      ∀ x, TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, generatorSemidirectHom_eq_iff]
    simp only [map_mul, FreeGroup.lift_apply_of, freeWordTransport_mul, freeWordTransport_of,
      (hT i j).eq, true_and, transportSquare_iff]
    exact forall_congr' fun _ ↦ eq_comm
  refine ⟨fun h i j ↦ (hcomm i j).mp ?_,
    fun h ↦ FreeGroup.commutator_le_ker_of_commute φ fun i j ↦ (hcomm i j).mpr (h i j)⟩
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ← MonoidHom.mem_ker]
  exact h (commutator_eq_closure (FreeGroup ι) ▸
    Subgroup.subset_closure (commutator_mem_commutatorSet _ _))

/-- **Word independence** for pairwise commuting generator permutations: under the transport
squares, words with the same displacement in `ι →₀ ℤ` have the same transport. -/
theorem freeWordTransport_eq_of_commute (T : ι → Equiv.Perm X)
    (hT : ∀ i j, Commute (T i) (T j)) (B : ι → X → H)
    (hsq : ∀ i j x, TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)))
    {w₁ w₂ : FreeGroup ι} (hw : wordDisp w₁ = wordDisp w₂) (x : X) :
    freeWordTransport T B w₁ x = freeWordTransport T B w₂ x := by
  refine ((generatorSemidirectHom_eq_iff T B w₁ w₂).mp ?_).2 x
  rw [MonoidHom.eq_iff]
  apply (commutator_le_ker_generatorSemidirectHom_iff T hT B).mpr hsq
  rw [← ker_wordDisp, MonoidHom.mem_ker, map_mul, map_inv, hw, inv_mul_cancel]

/-- For a quotient by the commutator subgroup, the semidirect transport kernel contains the
quotient kernel exactly when the generator transport squares hold. -/
theorem ker_le_generatorSemidirectHom_iff_of_ker_eq_commutator {G : Type*} [Group G]
    [MulAction G X] (q : FreeGroup ι →* G) (hker : q.ker = commutator (FreeGroup ι))
    (B : ι → X → H) :
    q.ker ≤ (generatorSemidirectHom (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B).ker ↔
      ∀ i j x, TransportSquare (B i x) (B j x)
        (B j (q (FreeGroup.of i) • x)) (B i (q (FreeGroup.of j) • x)) := by
  let T (i : ι) : Equiv.Perm X := MulAction.toPerm (q (FreeGroup.of i))
  have hT (i j : ι) : Commute (T i) (T j) := by
    have hc : Commute (q (FreeGroup.of i)) (q (FreeGroup.of j)) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement, ← MonoidHom.mem_ker, hker, commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)
    simpa only [T, MulAction.toPermHom_apply] using hc.map (MulAction.toPermHom G X)
  rw [hker]
  simpa only [T, MulAction.toPerm_apply] using commutator_le_ker_generatorSemidirectHom_iff T hT B

/-- Under the transport square condition, words with the same displacement in
`ι →₀ ℤ` yield equal transport. -/
theorem freeWordTransport_eq_of_transportSquare {τ : Type*} [MulAction (Multiplicative (ι →₀ ℤ)) τ]
    (B : ι → τ → H)
    (hsq : ∀ i j t, TransportSquare (B i t) (B j t)
      (B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t))
      (B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • t)))
    {w₁ w₂ : FreeGroup ι} (hw : wordDisp w₁ = wordDisp w₂) (t : τ) :
    freeWordTransport (fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))))
        B w₁ t =
      freeWordTransport (fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))))
        B w₂ t :=
  freeWordTransport_eq_of_commute _
    (fun _ _ ↦ by
      simpa only [MulAction.toPermHom_apply] using
        (Commute.all _ _).map (MulAction.toPermHom (Multiplicative (ι →₀ ℤ)) τ)) B
    (by simpa only [MulAction.toPerm_apply] using hsq) hw t

end TauCeti

