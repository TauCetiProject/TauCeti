/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Trivial

/-!
# Bounding global functions by evaluations

If evaluation at a finite family of rational points detects global functions, the
dimension of the space of global functions is at most the size of the family.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
universe u v

namespace AlgebraicGeometry.Scheme

open Modules
variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- A finite family of rational points detecting global functions bounds the dimension of
the zeroth cohomology of the structure sheaf. -/
theorem finrank_cohomology_zero_trivial_le_of_injective_eval
    {ι : Type v} [Finite ι] (p : ι → (Spec (.of k) ⟶ X))
    (h : ∀ i, p i ≫ X ↘ Spec (.of k) = 𝟙 _)
    (hinj : Function.Injective fun s : Γ(X, ⊤) ↦ fun i ↦ (p i).appTop s) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) ≤ Nat.card ι := by
  let := Fintype.ofFinite ι
  let : Algebra k Γ(X, ⊤) := ((X.baseRingToStructurePresheaf k).app (.op ⊤)).hom.toAlgebra
  let e (i : ι) := (Scheme.ΓSpecIso (.of k)).hom.hom.comp (p i).appTop.hom
  have he (i : ι) (a : k) : e i (algebraMap k Γ(X, ⊤) a) = a := by
    rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
      CommRingCat.hom_ofHom]
    change (Scheme.ΓSpecIso (.of k)).hom ((p i).appTop (baseRingToGlobalSections k X a)) = a
    simp [baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, h]
  let f : Γ(X, ⊤) →ₗ[k] (ι → k) :=
    LinearMap.pi fun i ↦ (show Γ(X, ⊤) →ₐ[k] k from { e i with commutes' := he i }).toLinearMap
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext i
    exact (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.injective (congrFun hxy i)
  rw [(trivialCohomologyZeroBaseLinearEquiv k X).finrank_eq, Nat.card_eq_fintype_card,
    ← Module.finrank_pi k (ι := ι)]
  exact LinearMap.finrank_le_finrank_of_injective hf

end AlgebraicGeometry.Scheme
