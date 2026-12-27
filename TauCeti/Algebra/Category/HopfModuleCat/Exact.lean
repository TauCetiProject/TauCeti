/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.HopfModuleCat.Monoidal
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Monoidal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# The tensor product of all bialgebra modules is biexact

Let `H` be a bialgebra over a field `k`. Tensoring with a fixed module, on either side, carries
short exact sequences in `HopfModuleCat k H` to short exact sequences. Injectivity, surjectivity
and exactness of the underlying maps do not see the action of `H`, and the underlying map of a
tensor product of morphisms is the tensor product over `k` of the underlying maps. Over a field
every module is flat, so tensoring over `k` preserves all three. No finiteness and no antipode
are needed.

Consequently the canonical exact structure on `HopfModuleCat k H` is monoidal. This is the input
for tensoring injective presentations, which models the suspension of the stable module category
of a finite-dimensional Hopf algebra by a tensor product, and for descending tensor products to
Grothendieck groups.

## Main results

* `TauCeti.HopfModuleCat.shortExact_of_ladder`: a short complex identified with a short exact
  pair of `k`-linear maps by `k`-linear equivalences is short exact.
* `TauCeti.HopfModuleCat.shortExact_map_tensorLeft`,
  `TauCeti.HopfModuleCat.shortExact_map_tensorRight`: tensoring with a fixed module preserves
  short exact sequences.
* `TauCeti.HopfModuleCat.preservesEpimorphisms_tensorLeft`,
  `TauCeti.HopfModuleCat.preservesEpimorphisms_tensorRight`: tensoring with a fixed module preserves
  epimorphisms.
* `TauCeti.HopfModuleCat.isMonoidal_abelian`: the canonical exact structure on
  `HopfModuleCat k H` is monoidal.

## References

* M. Khovanov, *Hopfological algebra and categorification at a root of unity: the first steps*,
  J. Knot Theory Ramifications 25 (2016), §1.
-/

public section

open CategoryTheory MonoidalCategory

universe u v

namespace TauCeti.HopfModuleCat

open BialgebraModule

section Algebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H]

/-- A short complex of modules is short exact when it is identified, by `k`-linear equivalences
commuting with its maps, with a short exact pair of `k`-linear maps. -/
theorem shortExact_of_ladder (S : ShortComplex (HopfModuleCat k H))
    {Y₁ Y₂ Y₃ : Type*} [AddCommGroup Y₁] [Module k Y₁] [AddCommGroup Y₂] [Module k Y₂]
    [AddCommGroup Y₃] [Module k Y₃] {f : Y₁ →ₗ[k] Y₂} {g : Y₂ →ₗ[k] Y₃}
    (e₁ : S.X₁ ≃ₗ[k] Y₁) (e₂ : S.X₂ ≃ₗ[k] Y₂) (e₃ : S.X₃ ≃ₗ[k] Y₃)
    (h₁₂ : f ∘ₗ e₁ = e₂ ∘ₗ S.f.hom.restrictScalars k)
    (h₂₃ : g ∘ₗ e₂ = e₃ ∘ₗ S.g.hom.restrictScalars k)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    S.ShortExact := by
  have c₁₂ : ⇑e₂ ∘ S.f.hom = f ∘ e₁ := congrArg DFunLike.coe h₁₂.symm
  have c₂₃ : ⇑e₃ ∘ S.g.hom = g ∘ e₂ := congrArg DFunLike.coe h₂₃.symm
  refine ModuleCat.shortComplex_shortExact (R := H) S
    ((Function.Exact.iff_of_ladder_linearEquiv h₁₂ h₂₃).1 hfg) ?_ ?_
  · exact Function.Injective.of_comp (f := e₂) (c₁₂ ▸ hf.comp e₁.injective)
  · exact Function.Surjective.of_comp_left (c₂₃ ▸ hg.comp e₂.surjective) e₃.injective

end Algebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- **Tensoring on the left is exact.** Tensoring with a fixed module on the left carries a short
exact sequence of modules over a bialgebra to a short exact sequence. -/
theorem shortExact_map_tensorLeft {S : ShortComplex (HopfModuleCat k H)} (hS : S.ShortExact)
    (M : HopfModuleCat k H) : (S.map (tensorLeft M)).ShortExact := by
  -- The underlying maps of `M ◁ S.f` and `M ◁ S.g` are `lTensor M` of those of `S.f` and `S.g`.
  refine shortExact_of_ladder _ (tensorEquiv k H M S.X₁) (tensorEquiv k H M S.X₂)
    (tensorEquiv k H M S.X₃) (f := (S.f.hom.restrictScalars k).lTensor M)
    (g := (S.g.hom.restrictScalars k).lTensor M) ?_ ?_ ?_ ?_ ?_
  · exact LinearMap.ext fun x ↦ (tensorEquiv_tensorMap k H LinearMap.id S.f.hom x).symm
  · exact LinearMap.ext fun x ↦ (tensorEquiv_tensorMap k H LinearMap.id S.g.hom x).symm
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ hS.moduleCat_injective_f
  · exact LinearMap.lTensor_surjective M hS.moduleCat_surjective_g
  · exact lTensor_exact M
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
      hS.moduleCat_surjective_g

/-- **Tensoring on the right is exact.** Tensoring with a fixed module on the right carries a
short exact sequence of modules over a bialgebra to a short exact sequence. -/
theorem shortExact_map_tensorRight {S : ShortComplex (HopfModuleCat k H)} (hS : S.ShortExact)
    (M : HopfModuleCat k H) : (S.map (tensorRight M)).ShortExact := by
  -- The underlying maps of `S.f ▷ M` and `S.g ▷ M` are `rTensor M` of those of `S.f` and `S.g`.
  refine shortExact_of_ladder _ (tensorEquiv k H S.X₁ M) (tensorEquiv k H S.X₂ M)
    (tensorEquiv k H S.X₃ M) (f := (S.f.hom.restrictScalars k).rTensor M)
    (g := (S.g.hom.restrictScalars k).rTensor M) ?_ ?_ ?_ ?_ ?_
  · exact LinearMap.ext fun x ↦ (tensorEquiv_tensorMap k H S.f.hom LinearMap.id x).symm
  · exact LinearMap.ext fun x ↦ (tensorEquiv_tensorMap k H S.g.hom LinearMap.id x).symm
  · exact Module.Flat.rTensor_preserves_injective_linearMap _ hS.moduleCat_injective_f
  · exact LinearMap.rTensor_surjective M hS.moduleCat_surjective_g
  · exact rTensor_exact M
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
      hS.moduleCat_surjective_g

/-- Tensoring on the left with a module preserves epimorphisms. -/
instance preservesEpimorphisms_tensorLeft (M : HopfModuleCat k H) :
    (tensorLeft M).PreservesEpimorphisms where
  preserves {X Y} f hf := by
    rw [ModuleCat.epi_iff_surjective] at hf ⊢
    intro y
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective M (g := f.hom.restrictScalars k) hf
      (tensorEquiv k H M Y y)
    exact ⟨(tensorEquiv k H M X).symm x, (tensorEquiv k H M Y).injective
      ((tensorEquiv_whiskerLeft_hom f _).trans
        ((congrArg _ (LinearEquiv.apply_symm_apply _ x)).trans hx))⟩

/-- Tensoring on the right with a module preserves epimorphisms. -/
instance preservesEpimorphisms_tensorRight (M : HopfModuleCat k H) :
    (tensorRight M).PreservesEpimorphisms where
  preserves {X Y} f hf := by
    rw [ModuleCat.epi_iff_surjective] at hf ⊢
    intro y
    obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective M (g := f.hom.restrictScalars k) hf
      (tensorEquiv k H Y M y)
    exact ⟨(tensorEquiv k H X M).symm x, (tensorEquiv k H Y M).injective
      ((tensorEquiv_whiskerRight_hom f _).trans
        ((congrArg _ (LinearEquiv.apply_symm_apply _ x)).trans hx))⟩

/-- **The tensor product of all bialgebra modules is biexact.** The canonical exact structure on
`HopfModuleCat k H` is monoidal. -/
instance isMonoidal_abelian : (ExactStructure.abelian (HopfModuleCat k H)).IsMonoidal where
  isConflationExact_tensorLeft M := ⟨fun hS => (ExactStructure.abelian_conflation _).2
    (shortExact_map_tensorLeft ((ExactStructure.abelian_conflation _).1 hS) M)⟩
  isConflationExact_tensorRight M := ⟨fun hS => (ExactStructure.abelian_conflation _).2
    (shortExact_map_tensorRight ((ExactStructure.abelian_conflation _).1 hS) M)⟩

end TauCeti.HopfModuleCat
