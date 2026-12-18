/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget

/-!
# Splitting an affine-base flag at one step

The flag scheme is the fiber product of the prefix and suffix flag schemes over the
Grassmannian of their common step. A containment between steps on opposite sides
of the cut follows by transitivity through that step. We check the pullback on
arbitrary affine test schemes so the comparison also sees nilpotents.

See M. Brion, *Lectures on the geometry of flag varieties*, §1.2.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  (k m : ℕ) (q : Fin (k + (m + 1)) → ℕ)

local notation "ι₁" => Fin.castLE (Nat.succ_le_succ (Nat.le_add_right k m))
local notation "ι₂" => Fin.natAdd k (m := m + 1)

-- The prefix agrees with the left branch of Fin.addCases up to the shared step.
-- At that step the two indices coincide definitionally, so both projections have
-- the same target Grassmannian even for a rank list q that depends on the index.
private theorem castLE_castSucc_eq_castAdd (i : Fin k) :
    ι₁ i.castSucc = i.castAdd (m + 1) := by
  apply Fin.ext
  simp

private theorem castLE_last_eq_natAdd_zero : ι₁ (Fin.last k) = ι₂ 0 := by
  apply Fin.ext
  simp

private theorem exists_glue_flag
    (U : ∀ i, G(q (ι₁ i), M; R)) (V : ∀ i, G(q (ι₂ i), M; R))
    (hu : ∀ ⦃i j⦄, i < j → (U i).toSubmodule ≤ (U j).toSubmodule)
    (hv : ∀ ⦃i j⦄, i < j → (V i).toSubmodule ≤ (V j).toSubmodule)
    (h : U (Fin.last k) = V 0) :
    ∃ W : ∀ i, G(q i, M; R),
      (∀ ⦃i j⦄, i < j → (W i).toSubmodule ≤ (W j).toSubmodule) ∧
      (∀ i, W (ι₁ i) = U i) ∧ (∀ i, W (ι₂ i) = V i) := by
  let W := Fin.addCases (motive := fun i ↦ G(q i, M; R))
    (m := k) (n := m + 1) (fun i ↦ U i.castSucc) V
  have hl (i : Fin k) : W (i.castAdd (m + 1)) = U i.castSucc := Fin.addCases_left i
  have hr (i : Fin (m + 1)) : W (ι₂ i) = V i := Fin.addCases_right i
  -- The rank of W depends on its index, so transport W along the two index equalities.
  have hprefix (i : Fin (k + 1)) : W (ι₁ i) = U i := by
    induction i using Fin.lastCases with
    | last =>
      refine (eq_of_heq (congr_arg_heq W (castLE_last_eq_natAdd_zero k m))).trans ?_
      exact (hr 0).trans h.symm
    | cast i =>
      exact (eq_of_heq (congr_arg_heq W (castLE_castSucc_eq_castAdd k m i))).trans (hl i)
  refine ⟨W, ?_, hprefix, hr⟩
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rw [hl, hl]
    exact fun hij ↦ hu (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · rw [hl, hr]
    intro _
    refine (hu (Fin.castSucc_lt_last _)).trans ?_
    rw [h]
    have hm : Monotone fun i ↦ (V i).toSubmodule := monotone_iff_forall_lt.mpr hv
    exact hm (Fin.zero_le _)
  · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
    omega
  · rw [hr, hr]
    exact fun hij ↦ hv ((Fin.natAdd_lt_natAdd_iff k).mp hij)

/-- Cutting a list of quotient ranks after its first `k + 1` entries and retaining
the last of these entries as the first of the remaining list gives a Cartesian square
over the Grassmannian at the cut. Either list may have just one entry. -/
theorem isPullback_flagSchemeForget_split :
    IsPullback (flagSchemeForget R M q (e := ι₁) (Fin.strictMono_castLE _).monotone).left
      (flagSchemeForget R M q (e := ι₂) (Fin.strictMono_natAdd k).monotone).left
      (flagSchemeπ R M (q ∘ ι₁) (Fin.last k)) (flagSchemeπ R M (q ∘ ι₂) 0) := by
  refine Scheme.isPullback_of_forall_spec ?_ fun A a b hab ↦ ?_
  · have hcut : flagSchemeπ R M q (ι₁ (Fin.last k)) = flagSchemeπ R M q (ι₂ 0) :=
      eq_of_heq (congr_arg_heq (flagSchemeπ R M q) (castLE_last_eq_natAdd_zero k m))
    exact (flagSchemeForget_π R M q _ _).trans (hcut.trans
      (flagSchemeForget_π R M q (e := ι₂) (Fin.strictMono_natAdd k).monotone 0).symm)
  have hbase : a ≫ (flagScheme R M (q ∘ ι₁)).hom = b ≫ (flagScheme R M (q ∘ ι₂)).hom := by
    rw [← flagSchemeπ_toSpec R M _ (Fin.last k), ← flagSchemeπ_toSpec R M (q ∘ ι₂) 0,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ toSpec R M _) hab
  let _ : Algebra R A := (Spec.preimage (a ≫ (flagScheme R M (q ∘ ι₁)).hom)).hom.toAlgebra
  let a' : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M (q ∘ ι₁) :=
    Over.homMk a (Spec.map_preimage _).symm
  let b' : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M (q ∘ ι₂) :=
    Over.homMk b (hbase.symm.trans (Spec.map_preimage _).symm)
  have h : (flagSchemeHomEquiv a').val (Fin.last k) = (flagSchemeHomEquiv b').val 0 :=
    toSchemeHom_injective (((toSchemeHom_flagSchemeHomEquiv_apply a' _).trans hab).trans
      (toSchemeHom_flagSchemeHomEquiv_apply b' _).symm)
  obtain ⟨W, hw, hl, hr⟩ := exists_glue_flag A (A ⊗[R] M) k m q _ _
    (flagSchemeHomEquiv a').property (flagSchemeHomEquiv b').property h
  let c : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M q := flagSchemeHomEquiv.symm ⟨W, hw⟩
  have project {n : ℕ} {e : Fin n → Fin (k + (m + 1))} (he : Monotone e)
      (x : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M (q ∘ e))
      (hx : ∀ i, W (e i) = (flagSchemeHomEquiv x).val i) :
      c.left ≫ (flagSchemeForget R M q he).left = x.left := by
    suffices c ≫ flagSchemeForget R M q he = x from congrArg Over.Hom.left this
    apply flagSchemeHomEquiv.injective
    refine Subtype.ext (funext fun i ↦ ?_)
    simp only [flagSchemeHomEquiv_comp_flagSchemeForget, c, Equiv.apply_symm_apply]
    exact hx i
  have ha := project (Fin.strictMono_castLE _).monotone a' hl
  have hb := project (Fin.strictMono_natAdd k).monotone b' hr
  refine ⟨c.left, ⟨ha, hb⟩, ?_⟩
  rintro d ⟨hd₁, hd₂⟩
  replace hd₁ := hd₁.trans ha.symm
  replace hd₂ := hd₂.trans hb.symm
  apply flagScheme_hom_ext
  · simpa using congrArg (· ≫ (flagScheme R M (q ∘ ι₁)).hom) hd₁
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [← castLE_castSucc_eq_castAdd k m i]
    simpa using congrArg (· ≫ flagSchemeπ R M (q ∘ ι₁) i.castSucc) hd₁
  | right i => simpa using congrArg (· ≫ flagSchemeπ R M (q ∘ ι₂) i) hd₂

end TauCeti.AlgebraicGeometry
