/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Differential graded subalgebras

A graded subalgebra preserved by the differential inherits the differential graded algebra
structure. The inclusion is a differential graded algebra map. This lets Sullivan filtration
stages be treated as differential graded algebras when constructing relative extensions.
We use the existing subalgebra grading and Mathlib's restriction of a linear map.
-/

public section

namespace Subalgebra

open TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} [GradedAlgebra 𝒜]
  (T : Subalgebra R A) [GradedAlgebra (T.grading 𝒜)]

/-- The restricted differential has the ambient value after subtype coercion. -/
@[simp]
theorem coe_restrict_apply (hd : ∀ a ∈ T, d a ∈ T) (a : T) :
    ((d.restrict (p := T.toSubmodule) (q := T.toSubmodule) hd a : T) : A) = d a :=
  LinearMap.coe_restrict_apply (f := d) (p := T.toSubmodule) (q := T.toSubmodule) hd a

/-- An invariant graded subalgebra inherits the differential graded algebra axioms. -/
theorem isDGAlgebra_restrict (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    IsDGAlgebra (T.grading 𝒜)
      (d.restrict (p := T.toSubmodule) (q := T.toSubmodule) hd) where
  map_mem ha := by
    rw [T.mem_grading_iff]
    simpa only [T.coe_restrict_apply hd] using hA.map_mem ((T.mem_grading_iff 𝒜).1 ha)
  sq_zero a := by
    apply Subtype.ext
    simpa only [T.coe_restrict_apply hd, Subalgebra.coe_zero] using hA.sq_zero (a : A)
  leibniz := fun {p} {a} ha b ↦ by
    apply Subtype.ext
    simpa only [T.coe_restrict_apply hd, Subalgebra.coe_mul, Subalgebra.coe_add,
      Subalgebra.coe_smul] using hA.leibniz ((T.mem_grading_iff 𝒜).1 ha) (b : A)

/-- The inclusion of an invariant graded subalgebra is a differential graded algebra map. -/
def dgVal (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    DGAlgHom (T.isDGAlgebra_restrict hA hd) hA where
  toGradedAlgHom := T.gradedVal 𝒜
  map_d' a := by
    simp only [coe_gradedVal, T.coe_restrict_apply hd]

/-- The underlying function of the DG inclusion is the subtype inclusion. -/
@[simp]
theorem coe_dgVal (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    ⇑(T.dgVal hA hd) = Subtype.val := by
  simp only [dgVal, DGAlgHom.coe_mk, coe_gradedVal]

/-- Forgetting differential compatibility gives the graded subalgebra inclusion. -/
@[simp]
theorem dgVal_toGradedAlgHom (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    (T.dgVal hA hd).toGradedAlgHom = T.gradedVal 𝒜 := by
  simp only [dgVal]

variable {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B}
  [GradedAlgebra ℬ] {dB : B →ₗ[R] B} {hB : IsDGAlgebra ℬ dB}

/-- Restrict the codomain of a DG map whose image lies in an invariant graded subalgebra. -/
def dgCodRestrict (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T)
    (f : DGAlgHom hB hA) (hf : ∀ b, f b ∈ T) :
    DGAlgHom hB (T.isDGAlgebra_restrict hA hd) where
  toAlgHom := f.toGradedAlgHom.toAlgHom.codRestrict T hf
  -- `AlgHom.coe_codRestrict` identifies the restricted value with the subtype pair `(f b, hf b)`.
  -- Membership in the induced grading is exactly ambient membership.
  map_mem hb := (T.mem_grading_iff 𝒜).2 (f.map_mem hb)
  map_d' b := by
    apply Subtype.ext
    simpa only [T.coe_restrict_apply hd, GradedAlgHom.coe_mk, AlgHom.coe_codRestrict,
      GradedAlgHom.coe_toAlgHom,
      DGAlgHom.coe_toGradedAlgHom] using f.map_d b

/-- Codomain restriction preserves the ambient value of a DG map. -/
@[simp]
theorem coe_dgCodRestrict_apply (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T)
    (f : DGAlgHom hB hA) (hf : ∀ b, f b ∈ T) (b : B) :
    ((T.dgCodRestrict hA hd f hf b : T) : A) = f b := by
  simp only [dgCodRestrict, DGAlgHom.coe_mk, GradedAlgHom.coe_mk, AlgHom.coe_codRestrict,
    GradedAlgHom.coe_toAlgHom, DGAlgHom.coe_toGradedAlgHom]

/-- The DG inclusion recovers a map from its codomain restriction. -/
@[simp]
theorem dgVal_comp_dgCodRestrict (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T)
    (f : DGAlgHom hB hA) (hf : ∀ b, f b ∈ T) :
    (T.dgVal hA hd).comp (T.dgCodRestrict hA hd f hf) = f := by
  ext b
  simp only [DGAlgHom.comp_apply, coe_dgVal, coe_dgCodRestrict_apply]

/-- Composition with the DG subalgebra inclusion is injective. -/
theorem dgVal_comp_injective (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    Function.Injective ((T.dgVal hA hd).comp :
      DGAlgHom hB (T.isDGAlgebra_restrict hA hd) → DGAlgHom hB hA) := by
  intro f g hfg
  apply DGAlgHom.ext
  intro b
  apply Subtype.val_injective
  simpa only [DGAlgHom.comp_apply, coe_dgVal] using DFunLike.congr_fun hfg b

/-- A DG map with image in an invariant graded subalgebra factors uniquely through its inclusion.
-/
theorem existsUnique_dgVal_comp_eq (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T)
    (f : DGAlgHom hB hA) (hf : ∀ b, f b ∈ T) :
    ∃! g : DGAlgHom hB (T.isDGAlgebra_restrict hA hd), (T.dgVal hA hd).comp g = f := by
  refine ⟨T.dgCodRestrict hA hd f hf, T.dgVal_comp_dgCodRestrict hA hd f hf, ?_⟩
  intro g hg
  exact T.dgVal_comp_injective hA hd (hg.trans (T.dgVal_comp_dgCodRestrict hA hd f hf).symm)

end Subalgebra
