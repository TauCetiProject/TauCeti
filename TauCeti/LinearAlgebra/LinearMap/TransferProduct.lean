/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Ordered products of scaled transfers

If `F ∘ Tᵢ`, multiplied by `cᵢ`, equals `Aᵢ ∘ F` for each index, the ordered product of
all the `Aᵢ` transfers the ordered product of the `Tᵢ` with clearing scalar `∏ᵢ cᵢ`.
The order is retained, so no commuting hypotheses on the operators are needed.
-/

public section

namespace LinearMap

variable {R V W ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Ordered products preserve intertwining identities with clearing scalars, multiplying
those scalars. Only the transfers at indices in the list are required. -/
theorem list_prod_comp_eq_smul_comp_list_prod (F : V →ₗ[R] W) (l : List ι)
    (T : ι → Module.End R V) (A : ι → Module.End R W) (c : ι → R)
    (h : ∀ i ∈ l, (A i).comp F = c i • F.comp (T i)) :
    (l.map A).prod.comp F = (l.map c).prod • F.comp (l.map T).prod := by
  induction l with
  | nil => simp [Module.End.one_eq_id]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_eq_comp]
    have htail := ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    calc
      _ = (l.map c).prod • (((A i).comp F).comp (l.map T).prod) := by
        simp [comp_assoc, htail, comp_smul]
      _ = _ := by
        simp [h i List.mem_cons_self, smul_comp, smul_smul, comp_assoc, mul_comm]

/-- A scaled transfer identity for one operator transfers its powers with the corresponding
power of the clearing scalar. -/
theorem pow_comp_eq_smul_comp_pow (F : V →ₗ[R] W) {T : Module.End R V} {A : Module.End R W}
    {c : R} (h : A.comp F = c • F.comp T) (n : ℕ) :
    (A ^ n).comp F = c ^ n • F.comp (T ^ n) := by
  simpa only [List.map_replicate, List.prod_replicate] using
    F.list_prod_comp_eq_smul_comp_list_prod (List.replicate n ()) (fun _ ↦ T) (fun _ ↦ A)
      (fun _ ↦ c) (fun _ _ ↦ h)

end LinearMap
