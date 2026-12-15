/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.Group.Action.TransportSquare
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor.Basic
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Finsupp
import TauCeti.Algebra.Group.Action.End
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

/-!
# Group-valued transport along free words

Transport along words in a family of permutations factors through
`(X → H) ⋊[mulAutArrow] Equiv.Perm X`. Transport descends through a surjective
homomorphism from a free group when its kernel acts trivially, in particular for a group
presentation or for commuting time directions satisfying the transport square.
-/

public section

open MulAction TauCeti.AutomorphicBundles

/-- The presented-group generator is the image of the corresponding free-group generator. -/
theorem PresentedGroup.of_eq_mk_of {ι : Type*} {rels : Set (FreeGroup ι)} (i : ι) :
    PresentedGroup.of (rels := rels) i = PresentedGroup.mk rels (FreeGroup.of i) :=
  rfl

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
  dsimp only; rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

@[simp]
theorem freeWordTransport_of_inv (i : ι) (x : X) :
    freeWordTransport T B (FreeGroup.of i)⁻¹ x = (B i ((T i)⁻¹ x))⁻¹ := by
  rw [freeWordTransport_def, map_inv, map_inv, generatorSemidirectHom_of,
    FreeGroup.lift_apply_of, SemidirectProduct.inv_left,
    mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def, inv_inv, Pi.inv_apply,
    ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Concatenation rule for free-group word transport. -/
theorem freeWordTransport_mul (w₁ w₂ : FreeGroup ι) (x : X) :
    freeWordTransport T B (w₁ * w₂) x =
      freeWordTransport T B w₁ (FreeGroup.lift T w₂ x) * freeWordTransport T B w₂ x := by
  simp only [freeWordTransport_def, map_mul, SemidirectProduct.mul_left, Pi.mul_apply,
    mulAutArrow_apply_apply_eq_apply_inv_smul, generatorSemidirectHom_right, Equiv.Perm.smul_def,
    Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (FreeGroup.lift T w₁)⁻¹, inv_mul_cancel,
    Equiv.Perm.one_apply]

/-- Inversion rule for free-group word transport. -/
theorem freeWordTransport_inv (w : FreeGroup ι) (x : X) :
    freeWordTransport T B w⁻¹ x = (freeWordTransport T B w ((FreeGroup.lift T w)⁻¹ x))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := freeWordTransport_mul T B w w⁻¹ x
  rw [mul_inv_cancel, freeWordTransport_one, map_inv] at h
  exact h.symm

end FreeWord

section QuotientDescent

variable {ι G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- Evaluating the lifted generator permutations agrees with the action of the word's image. -/
theorem lift_toPerm_apply (q : FreeGroup ι →* G) (w : FreeGroup ι) (x : X) :
    FreeGroup.lift (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) w x = q w • x := by
  have h : FreeGroup.lift (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) =
      (MulAction.toPermHom G X).comp q :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, MulAction.toPermHom_apply]
  rw [h, MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply]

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
      simpa only [map_inv, FreeGroup.lift_apply_of] using lift_toPerm_apply q (FreeGroup.of i)⁻¹ x
    rw [map_inv, freeWordTransport_of_inv, hi, ← hgen, ← C.map_inv_smul, smul_inv_smul]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, C.map_mul, freeWordTransport_mul, ih₁, ih₂, lift_toPerm_apply]

/-- Two words with the same image in `G` yield equal transport whenever a cocycle extends `B`. -/
theorem freeWordTransport_eq_of_eq_on_quotient (q : FreeGroup ι →* G) {B : ι → X → H}
    (C : AutomorphyFactor G X H) (hgen : ∀ i x, C (q (FreeGroup.of i)) x = B i x)
    {w₁ w₂ : FreeGroup ι} (hw : q w₁ = q w₂) (x : X) :
    freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w₁ x =
      freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w₂ x := by
  rw [← C.apply_eq_freeWordTransport q hgen w₁ x, hw,
    C.apply_eq_freeWordTransport q hgen w₂ x]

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

/-- An action 1-cocycle on a quotient `G` of `FreeGroup ι` extending `B` exists uniquely iff
`q.ker ≤ (generatorSemidirectHom T B).ker`, where `T i = toPerm (q (of i))`. -/
theorem existsUnique_automorphyFactor_of_surjective (q : FreeGroup ι →* G)
    (hq : Function.Surjective q) (B : ι → X → H) :
    (∃! C : AutomorphyFactor G X H, ∀ i x, C (q (FreeGroup.of i)) x = B i x) ↔
      q.ker ≤ (generatorSemidirectHom (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B).ker := by
  let T : ι → Equiv.Perm X := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  refine ⟨fun ⟨C, hgen, _⟩ r hr ↦ ?_, fun hker ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hr
    exact (mem_ker_generatorSemidirectHom_iff T B r).mpr
      ⟨Equiv.ext fun x ↦ by simp [T, lift_toPerm_apply, hr], fun x ↦ by
        rw [← C.apply_eq_freeWordTransport q hgen r x, hr, C.map_one]⟩
  · let ψ := q.liftOfSurjective hq ⟨generatorSemidirectHom T B, hker⟩
    have hψ (w : FreeGroup ι) : ψ (q w) = generatorSemidirectHom T B w :=
      q.liftOfRightInverse_comp_apply _ _ _ w
    have hword (w : FreeGroup ι) (x : X) :
        (ψ (q w)).left (q w • x) = freeWordTransport T B w x := by
      rw [hψ, freeWordTransport_def, show FreeGroup.lift T w x = q w • x from
        lift_toPerm_apply q w x]
    let C : AutomorphyFactor G X H :=
      ⟨fun g x ↦ (ψ g).left (g • x), fun x ↦ by simp, fun g₁ g₂ x ↦ by
        rcases hq g₁ with ⟨w₁, rfl⟩; rcases hq g₂ with ⟨w₂, rfl⟩
        simp only [← map_mul, hword, freeWordTransport_mul]
        rw [show FreeGroup.lift T w₂ x = q w₂ • x from lift_toPerm_apply q w₂ x]⟩
    refine ⟨C, fun i x ↦ ?_, fun C' hgen ↦ ?_⟩
    · simp only [C, AutomorphyFactor.coe_mk, hword, freeWordTransport_of]
    · apply AutomorphyFactor.ext
      intro g x
      rcases hq g with ⟨w, rfl⟩
      simp only [C, AutomorphyFactor.coe_mk, hword]
      exact C'.apply_eq_freeWordTransport q hgen w x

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
  rw [existsUnique_automorphyFactor_of_surjective q QuotientGroup.mk_surjective B, hker]
  refine ⟨fun h r hr x ↦ ((mem_ker_generatorSemidirectHom_iff T B r).mp
      (h (Subgroup.subset_normalClosure hr))).2 x, fun h ↦ Subgroup.normalClosure_le_normal
      fun r hr ↦ (mem_ker_generatorSemidirectHom_iff T B r).mpr ⟨?_, h r hr⟩⟩
  apply Equiv.ext
  intro x
  simp only [T, lift_toPerm_apply, Equiv.Perm.one_apply, q]
  rw [PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hr), one_smul]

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
      Pi.mul_apply, mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def,
      ← Equiv.Perm.mul_apply] at hleft
    rw [inv_mul_cancel_left, inv_mul_cancel, Equiv.Perm.one_apply, hT i j, inv_mul_cancel_left,
      inv_mul_cancel, Equiv.Perm.one_apply] at hleft
    exact hleft.symm
  · ext x
    · simp only [φ, generatorSemidirectHom_of, SemidirectProduct.mul_left,
        Pi.mul_apply, mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def]
      have hcomm : (T j)⁻¹ ((T i)⁻¹ x) = (T i)⁻¹ ((T j)⁻¹ x) := by
        simpa [mul_inv_rev] using congrArg (fun p : Equiv.Perm X ↦ (p⁻¹ : Equiv.Perm X) x) (hT i j)
      have hsq := hB i j ((T j)⁻¹ ((T i)⁻¹ x))
      have hid1 : T i ((T j)⁻¹ ((T i)⁻¹ x)) = (T j)⁻¹ x := by
        rw [hcomm, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have hid2 : T j ((T j)⁻¹ ((T i)⁻¹ x)) = (T i)⁻¹ x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [hid1, hid2] at hsq; rw [← hcomm]; exact hsq.symm
    · exact congrArg (· x) (hT i j)

/-- An action 1-cocycle for `Multiplicative (ι →₀ ℤ)` extending generator values `B` exists uniquely
iff `B` satisfies the commuting square relations. -/
theorem existsUnique_automorphyFactor_finsupp_iff [MulAction (Multiplicative (ι →₀ ℤ)) X]
    (B : ι → X → H) :
    (∃! C : AutomorphyFactor (Multiplicative (ι →₀ ℤ)) X H,
        ∀ i x, C (.ofAdd (Finsupp.single i 1)) x = B i x) ↔
      ∀ i j x, TimeSquare (B i x) (B j x)
        (B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • x))
        (B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • x)) := by
  let T : ι → Equiv.Perm X :=
    fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)))
  have hT (i j : ι) : T i * T j = T j * T i := by
    ext x; simp only [T, Equiv.Perm.coe_mul, Function.comp_apply, MulAction.toPerm_apply,
      ← mul_smul, ← ofAdd_add]; rw [add_comm]
  simp_rw [← wordDisp_of]
  rw [existsUnique_automorphyFactor_of_surjective wordDisp wordDisp_surjective B, wordDisp_ker]
  simp_rw [wordDisp_of]
  simpa only [T, MulAction.toPerm_apply] using
    commutator_le_ker_generatorSemidirectHom_iff T hT B

/-- Under the transport square condition, words with the same displacement in
`ι →₀ ℤ` yield equal transport. -/
theorem freeWordTransport_eq_of_timeSquare {τ : Type*} [MulAction (Multiplicative (ι →₀ ℤ)) τ]
    (B : ι → τ → H)
    (hsq : ∀ i j t, TimeSquare (B i t) (B j t)
      (B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t))
      (B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • t)))
    {w₁ w₂ : FreeGroup ι} (hw : wordDisp w₁ = wordDisp w₂) (t : τ) :
    freeWordTransport (fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))))
        B w₁ t =
      freeWordTransport (fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))))
        B w₂ t := by
  obtain ⟨C, hgen, _⟩ := (existsUnique_automorphyFactor_finsupp_iff B).mpr hsq
  simpa only [wordDisp_of] using freeWordTransport_eq_of_eq_on_quotient (wordDisp (ι := ι))
    C (fun i x ↦ by simpa only [wordDisp_of] using hgen i x) hw t

end QuotientDescent

end TauCeti
