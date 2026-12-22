/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Restricted.Irreducible
import TauCeti.RepresentationTheory.Irreducible

/-!
# Checks for irreducible restricted tensor products

* Rescaling the references by units does not change the restricted tensor product up to equivalence,
  so the references are not determined by it, only their lines are.
* For trivial groups, an irreducible restricted tensor product and all its irreducible factors are
  one-dimensional.
-/

public section

open Filter Function TauCeti
open scoped RestrictedProduct

namespace Representation

/-- An irreducible representation of a trivial group is one-dimensional. -/
theorem IsIrreducible.finrank_eq_one_of_subsingleton {k G V : Type*} [Field k] [Group G]
    [Subsingleton G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) : Module.finrank k V = 1 := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := IsIrreducible.span_range_apply_eq_top (ρ := ρ) hv
  have hr : (Set.range fun g ↦ ρ g v) = {v} := by
    ext x
    simp [Subsingleton.elim _ (1 : G), eq_comm]
  rw [hr] at h
  rw [← finrank_top k V, ← h, finrank_span_singleton hv]

variable {ι : Type*} [DecidableEq ι] {k : Type*} [Field k]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : ∀ i, Representation k (G i) (W i)} {w : ∀ i, W i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

-- Rescaling the references gives an equivalent restricted tensor product.
example (c : ι → kˣ) (hw' : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (c i • w i) = c i • w i) :
    Nonempty ((restrictedTensor ρ w hw).Equiv (restrictedTensor ρ (fun i ↦ c i • w i) hw')) :=
  ⟨.restrictedTensor hw hw' (fun i ↦ .mk (LinearEquiv.smulOfUnit (c i)) fun g ↦ by
    ext v; simp [LinearEquiv.smulOfUnit]) (by simp [LinearEquiv.smulOfUnit])⟩

-- For trivial groups, irreducible factors give a one-dimensional restricted tensor product.
example [∀ i, Subsingleton (G i)] (hρ : ∀ i, (ρ i).IsIrreducible)
    (hw0 : ∀ᶠ i in cofinite, w i ≠ 0) :
    (∀ i, Module.finrank k (W i) = 1) ∧ Module.finrank k (RestrictedTensor k W w) = 1 := by
  have h1 (i : ι) : Module.finrank k (W i) = 1 := (hρ i).finrank_eq_one_of_subsingleton
  have : Subsingleton (Πʳ i, [G i, K i]) :=
    ⟨fun x y ↦ DFunLike.ext x y fun i ↦ Subsingleton.elim (x i) (y i)⟩
  refine ⟨h1, (isIrreducible_restrictedTensor hw hρ (fun i hi ↦ absurd (fun f ↦ ?_) hi)
    hw0).finrank_eq_one_of_subsingleton⟩
  obtain ⟨c, hc, -⟩ := f.toLinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (h1 i)
  exact ⟨c, DFunLike.ext _ _ fun v ↦ (LinearMap.congr_fun hc v).symm⟩

end Representation
