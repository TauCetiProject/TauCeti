/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Submodules strictly between two submodules

For submodules `p ≤ q` of a module `M` and a copy `r` of `p` inside `q`, the interval
correspondence `Submodule.iccOrderIsoQuotientOfMapEq` sends `p` to `⊥` and `q` to `⊤`. It
therefore restricts to an order isomorphism `Submodule.iooOrderIsoQuotientOfMapEq` between the
submodules strictly between `p` and `q` and the proper nonzero submodules of `q ⧸ r`.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The submodules strictly between `p` and `q` correspond to the proper nonzero submodules of
`q ⧸ r`, for a copy `r` of `p` inside `q`: this is the interval correspondence
`Submodule.iccOrderIsoQuotientOfMapEq` restricted to the open interval. -/
def iooOrderIsoQuotientOfMapEq {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) :
    Set.Ioo p q ≃o {W : Submodule R (q ⧸ r) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  let e := iccOrderIsoQuotientOfMapEq r hr
  have hpq : p ≤ q := hr ▸ map_subtype_le q r
  have hbot : e ⟨p, le_rfl, hpq⟩ = ⊥ := e.map_bot' (fun N ↦ N.property.1) fun _ ↦ bot_le
  have htop : e ⟨q, hpq, le_rfl⟩ = ⊤ := e.map_top' (fun N ↦ N.property.2) fun _ ↦ le_top
  { toFun N := ⟨e ⟨N, N.property.1.le, N.property.2.le⟩, by
      rw [← bot_lt_iff_ne_bot, ← lt_top_iff_ne_top, ← hbot, ← htop, e.lt_iff_lt, e.lt_iff_lt]
      exact N.property⟩
    invFun W := ⟨(e.symm W).val, by
      have hbot' : e.symm ⊥ = ⟨p, le_rfl, hpq⟩ := by rw [← hbot, e.symm_apply_apply]
      have htop' : e.symm ⊤ = ⟨q, hpq, le_rfl⟩ := by rw [← htop, e.symm_apply_apply]
      have h₁ := e.symm.lt_iff_lt.2 (bot_lt_iff_ne_bot.2 W.property.1)
      have h₂ := e.symm.lt_iff_lt.2 (lt_top_iff_ne_top.2 W.property.2)
      rw [hbot'] at h₁
      rw [htop'] at h₂
      exact ⟨h₁, h₂⟩⟩
    left_inv N := by
      ext1
      simp only [OrderIso.symm_apply_apply]
    right_inv W := Subtype.ext (e.apply_symm_apply W.val)
    map_rel_iff' := e.le_iff_le }

/-- The open-interval correspondence takes the same values as the correspondence for the closed
interval. -/
@[simp]
theorem coe_iooOrderIsoQuotientOfMapEq_apply {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) (N : Set.Ioo p q) :
    (iooOrderIsoQuotientOfMapEq r hr N).val =
      iccOrderIsoQuotientOfMapEq r hr ⟨N, Set.Ioo_subset_Icc_self N.property⟩ :=
  -- By definition, the open-interval correspondence is computed by the closed one.
  (rfl)

/-- A representative belongs to the quotient submodule in the open-interval correspondence
exactly when its underlying ambient element belongs to the corresponding submodule. -/
theorem mk_mem_iooOrderIsoQuotientOfMapEq_iff {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) (N : Set.Ioo p q) (x : q) :
    Submodule.Quotient.mk x ∈ (iooOrderIsoQuotientOfMapEq r hr N).val ↔ (x : M) ∈ N.val := by
  rw [coe_iooOrderIsoQuotientOfMapEq_apply, mk_mem_iccOrderIsoQuotientOfMapEq_iff]

/-- An ambient representative belongs to the submodule corresponding to `W` in the open-interval
correspondence exactly when its quotient class belongs to `W`. -/
@[simp]
theorem mem_iooOrderIsoQuotientOfMapEq_symm_apply_iff {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) (W : {W : Submodule R (q ⧸ r) // W ≠ ⊥ ∧ W ≠ ⊤}) (x : q) :
    (x : M) ∈ ((iooOrderIsoQuotientOfMapEq r hr).symm W).val ↔
      Submodule.Quotient.mk x ∈ W.val := by
  rw [iooOrderIsoQuotientOfMapEq]
  exact mem_iccOrderIsoQuotientOfMapEq_symm_apply_iff r hr _ x

end Submodule
