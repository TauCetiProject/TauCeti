/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.LinearAlgebra.TensorProduct.Span

/-!
# Surjectivity of the multiplication of sections

Let `F` and `G` be sheaves of modules on a scheme `X` and `U` an open of `X`. The tensor map of the
sections functor is the multiplication `Γ(U, F) ⊗ Γ(U, G) ⟶ Γ(U, F ⊗ G)`; it is surjective when
every section of `F ⊗ G` over `U` is a sum of products `a ⊗ b`. This file shows that this can be
tested on generators, as for every linear map on a tensor product
(`LinearMap.surjective_iff_span_image2_tmul_eq_top`).

## Main results

In the namespace `TauCeti.AlgebraicGeometry.Scheme.Modules`:

* `sectionsFunctor_μ_apply_mem`: the multiplication takes its values in every subset closed under
  addition that contains the products.
* `surjective_sectionsFunctor_μ_iff_span_image2_eq_top`: for a semiring `R` acting
  compatibly with the functions on `U`, the multiplication of sections over `U` is surjective if and
  only if the products of generators generate. For global sections on a scheme over `Spec R` this is
  `surjective_sectionsFunctor_μ_top_iff_span_image2_eq_top`.

## References

* D. Mumford, *Varieties defined by quadratic equations*, in: Questions on Algebraic Varieties
  (C.I.M.E., 1969), Cremonese, 1970, pp. 29–100, §2, where the kernel and the cokernel of
  these multiplication maps are studied for line bundles.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {F G : X.Modules}

/-- The multiplication of sections takes its values in every subset closed under addition, for
example a submodule, that contains the products `a ⊗ b`. -/
theorem sectionsFunctor_μ_apply_mem {U : X.Opens} {T : Type*} [SetLike T Γ(F ⊗ G, U)]
    [AddMemClass T Γ(F ⊗ G, U)] {P : T}
    (h : ∀ (a : Γ(F, U)) (b : Γ(G, U)), tmulRight F b a ∈ P)
    (w : ((sectionsFunctor U).obj F ⊗ (sectionsFunctor U).obj G : ModuleCat Γ(X, U))) :
    Functor.LaxMonoidal.μ (sectionsFunctor U) F G w ∈ P :=
  let φ : Γ(F, U) ⊗[Γ(X, U)] Γ(G, U) →ₗ[Γ(X, U)] Γ(F ⊗ G, U) :=
    (Functor.LaxMonoidal.μ (sectionsFunctor U) F G).hom
  TensorProduct.apply_mem_of_forall_tmul φ (fun a b ↦ tmulRight_apply F b a ▸ h a b) w

/-- **Multiplication of sections on generators.** Let `U` be an open of a scheme `X`, and let the
semiring `R` act on the sections over `U` of `F`, `G` and `F ⊗ G` so that maps from the
first two to the third which are linear over the functions on `U` are `R`-linear; if `X` is a scheme
over a commutative ring `R`, these can be the actions `Scheme.Modules.sectionsBaseModule`. Let `A`
and `B` generate the `R`-modules `Γ(U, F)` and `Γ(U, G)`. The multiplication
`Γ(U, F) ⊗ Γ(U, G) ⟶ Γ(U, F ⊗ G)` is surjective if and only if the products `a ⊗ b` with `a ∈ A`
and `b ∈ B` generate the `R`-module `Γ(U, F ⊗ G)`. -/
theorem surjective_sectionsFunctor_μ_iff_span_image2_eq_top (R : Type*) [Semiring R]
    {U : X.Opens} [Module R Γ(F, U)] [Module R Γ(G, U)] [Module R Γ(F ⊗ G, U)]
    [LinearMap.CompatibleSMul Γ(F, U) Γ(F ⊗ G, U) R Γ(X, U)]
    [LinearMap.CompatibleSMul Γ(G, U) Γ(F ⊗ G, U) R Γ(X, U)]
    {A : Set Γ(F, U)} {B : Set Γ(G, U)}
    (hA : Submodule.span R A = ⊤) (hB : Submodule.span R B = ⊤) :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) F G) ↔
      Submodule.span R (Set.image2 (fun a b ↦ tmulRight F b a) A B) = ⊤ := by
  let φ : Γ(F, U) ⊗[Γ(X, U)] Γ(G, U) →ₗ[Γ(X, U)] Γ(F ⊗ G, U) :=
    (Functor.LaxMonoidal.μ (sectionsFunctor U) F G).hom
  rw [Set.image2_congr fun a _ b _ ↦ tmulRight_apply F b a]
  exact φ.surjective_iff_span_image2_tmul_eq_top R hA hB

/-- Let `A` and `B` generate the `R`-modules of global sections of `F` and `G` on a scheme over
`Spec R`. The multiplication of global sections of `F` and `G` is surjective if and only if the
products `a ⊗ b` with `a ∈ A` and `b ∈ B` generate the `R`-module of global sections of `F ⊗ G`. -/
theorem surjective_sectionsFunctor_μ_top_iff_span_image2_eq_top (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] {A : Set Γ(F, ⊤)} {B : Set Γ(G, ⊤)}
    (hA : Submodule.span R A = ⊤) (hB : Submodule.span R B = ⊤) :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor (⊤ : X.Opens)) F G) ↔
      Submodule.span R (Set.image2 (fun a b ↦ tmulRight F b a) A B) = ⊤ :=
  let _ : Algebra R Γ(X, ⊤) := X.algebraOfOver R ⊤
  have (M : X.Modules) : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun r s ↦
    (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm
  surjective_sectionsFunctor_μ_iff_span_image2_eq_top R hA hB

end TauCeti.AlgebraicGeometry.Scheme.Modules
