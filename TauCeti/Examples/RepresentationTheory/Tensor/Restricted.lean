/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Restricted.Irreducible
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Checks for irreducible restricted tensor products

* Rescaling the references by units does not change the restricted tensor product up to equivalence,
  so it does not determine the references.
* For trivial groups, an irreducible restricted tensor product and all its irreducible factors are
  one-dimensional.
-/

public section

open Filter Function TauCeti
open scoped RestrictedProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {k : Type*} [Field k]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : ∀ i, Representation k (G i) (W i)} {w : ∀ i, W i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

-- Rescaling the references gives an equivalent restricted tensor product.
example (c : ι → kˣ) :
    Nonempty ((restrictedTensor ρ w hw).Equiv (restrictedTensor ρ (fun i ↦ c i • w i)
      (hw.mono fun i hi g hg ↦ by simp [Units.smul_def, hi g hg]))) :=
  ⟨.restrictedTensor hw _ (fun i ↦ .mk (LinearEquiv.smulOfUnit (c i)) fun g ↦ by
    ext v; simp) (by simp [Units.smul_def])⟩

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
