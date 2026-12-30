/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.Localization.Finiteness

/-!
# Spans over an algebra of images of linear maps

Let `f` be an `R`-linear map from `E` into a module over an `R`-algebra `A`. The image of a subset
of `E` spans a submodule over `A`. An example of `f` is the extension of scalars of linear maps,
from the `R`-linear maps `M → N` to the `A`-linear maps `A ⊗ M → A ⊗ N`.

## Main results

* `LinearMap.comp_mem_span_image_baseChangeHom`: if the composites of maps in `s` and `t` lie in
  `u`, the composites of maps in the spans over `A` of the extensions of scalars of `s` and `t` lie
  in the span of the extensions of scalars of `u`.
* `LinearMap.mem_span_residueField_image_iff_exists_smul_eq`: an element lies in the span of the
  image of a submodule over the residue field of a prime `p` exactly when a multiple of it by a
  scalar of `R` outside `p` lies in the image.
-/

public section

open TensorProduct

namespace LinearMap

/-- If every composite `f ∘ g` with `f ∈ s` and `g ∈ t` lies in `u`, the same holds for the spans
over an algebra `A` of the extensions of scalars of the maps in `s`, `t` and `u`. -/
theorem comp_mem_span_image_baseChangeHom {R A M N P : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P]
    [Module R P] {s : Set (N →ₗ[R] P)} {t : Set (M →ₗ[R] N)} {u : Set (M →ₗ[R] P)}
    (h : ∀ f ∈ s, ∀ g ∈ t, f ∘ₗ g ∈ u) {f : A ⊗[R] N →ₗ[A] A ⊗[R] P}
    (hf : f ∈ Submodule.span A (baseChangeHom R A N P '' s)) {g : A ⊗[R] M →ₗ[A] A ⊗[R] N}
    (hg : g ∈ Submodule.span A (baseChangeHom R A M N '' t)) :
    f ∘ₗ g ∈ Submodule.span A (baseChangeHom R A M P '' u) := by
  refine BilinMap.apply_apply_mem_of_mem_span _ _ _
    (llcomp A (A ⊗[R] M) (A ⊗[R] N) (A ⊗[R] P)) ?_ f g hf hg
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  exact Submodule.subset_span ⟨f ∘ₗ g, h f hf g hg, baseChange_comp ..⟩

/-- An element lies in the span over the residue field of a prime `p` of the image of a submodule
`U` if and only if its multiple by some `s ∈ R` outside `p` lies in the image. The analogue for
localizations is `LinearMap.mem_span_image_iff_exists_smul_eq`. -/
theorem mem_span_residueField_image_iff_exists_smul_eq {R E X : Type*} [CommRing R]
    [AddCommMonoid E] [Module R E] [AddCommMonoid X] [Module R X] (f : E →ₗ[R] X) (p : Ideal R)
    [p.IsPrime] [Module p.ResidueField X] [IsScalarTower R p.ResidueField X] (U : Submodule R E)
    {x : X} : x ∈ Submodule.span p.ResidueField (f '' U) ↔ ∃ s ∉ p, ∃ u ∈ U, s • x = f u := by
  -- The residue field is the fraction field of `R ⧸ p`, so denominators can be cleared there.
  let : Module (R ⧸ p) X := .compHom X (algebraMap (R ⧸ p) p.ResidueField)
  have : IsScalarTower (R ⧸ p) p.ResidueField X := .of_compHom _ _ _
  have : IsScalarTower R (R ⧸ p) X := .of_algebraMap_smul fun r y ↦ by
    rw [← algebraMap_smul p.ResidueField, ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have hP : (Submodule.span (R ⧸ p) (f '' U) : Set X) = f '' U := by
    rw [← Submodule.coe_restrictScalars R,
      Submodule.restrictScalars_span R (R ⧸ p) Ideal.Quotient.mk_surjective, ← Submodule.map_coe,
      Submodule.span_eq]
  have key := mem_span_image_iff_exists_smul_eq (K := p.ResidueField) (id (R := R ⧸ p) (M := X))
    (nonZeroDivisors (R ⧸ p)) (Submodule.span (R ⧸ p) (f '' U)) (y := x)
  rw [id_coe, Set.image_id, hP] at key
  have hs (s : R) : Ideal.Quotient.mk p s • x = s • x := by
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  simp only [key, ← SetLike.mem_coe (p := Submodule.span (R ⧸ p) (f '' U)), hP,
    Ideal.Quotient.mk_surjective.exists, mem_nonZeroDivisors_iff_ne_zero, ne_eq,
    Ideal.Quotient.eq_zero_iff_mem, hs, Set.exists_mem_image, SetLike.mem_coe, id_eq]

end LinearMap
