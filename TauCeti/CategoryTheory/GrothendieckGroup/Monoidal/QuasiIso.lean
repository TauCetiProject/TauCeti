/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.QuasiIso.Basic
import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry

/-!
# Tensor products and `K₀` of complexes modulo quasi-isomorphisms

Let `K` be a K-flat cochain complex with flat terms in an abelian monoidal category with exact
countable coproducts. Tensoring with `K` preserves short exact sequences of complexes, because the
terms of `K` are flat, and quasi-isomorphisms, because `K` is K-flat. It therefore respects the
relations which define the groups `TauCeti.QuasiIsoK0`
(`TauCeti.QuasiIsoK0.PreservesRelations.tensorObj_left`), for any classes of complexes which the
tensor product relates. In a braided category the same holds for tensoring on the other side
(`TauCeti.QuasiIsoK0.PreservesRelations.tensorObj_flip`). By `TauCeti.QuasiIsoK0.map₂`, the tensor
product then induces biadditive products `QuasiIsoK0 P →+ QuasiIsoK0 Q →+ QuasiIsoK0 R` for classes
`P` and `Q` of such complexes.

Both conditions hold for bounded complexes with flat terms
(`CochainComplex.isKFlat_of_bounded_flat`), such as bounded complexes of vector bundles.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace TauCeti.QuasiIsoK0.PreservesRelations

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HasTensor K L] {P Q : ObjectProperty (CochainComplex C ℤ)}

/-- In a braided category, if tensoring on the left with `K` respects the relations of
`TauCeti.QuasiIsoK0`, then so does tensoring on the right with `K`. -/
theorem tensorObj_flip [BraidedCategory C] [Q.IsClosedUnderIsomorphisms] {K : CochainComplex C ℤ}
    (hK : PreservesRelations P Q ((curriedTensor C).map₂CochainComplex.obj K)) :
    PreservesRelations P Q ((curriedTensor C).map₂CochainComplex.flip.obj K) :=
  hK.of_iso (NatIso.ofComponents (fun L ↦ tensorBraiding K L)
    fun f ↦ tensorBraiding_hom_naturality (𝟙 K) f)

/-- Tensoring on the left with a K-flat complex with flat terms respects the relations of
`TauCeti.QuasiIsoK0`. -/
theorem tensorObj_left
    [∀ n : ℤ, HasColimitsOfShape (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n})) C]
    [∀ n : ℤ, HasExactColimitsOfShape
      (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n})) C]
    (K : CochainComplex C ℤ) [K.IsKFlat] [∀ p, PreservesFiniteLimits (tensorLeft (K.X p))]
    [∀ p, PreservesFiniteColimits (tensorLeft (K.X p))] (h : ∀ ⦃L⦄, P L → Q (tensorObj K L)) :
    PreservesRelations P Q ((curriedTensor C).map₂CochainComplex.obj K) where
  prop_obj _ hL := h hL
  shortExact _ hS _ _ _ := shortExact_tensorLeftShortComplex_of_preservesFiniteLimits K hS
  quasiIso _ _ f _ _ _ := inferInstanceAs (QuasiIso (tensorHom (𝟙 K) f))

end TauCeti.QuasiIsoK0.PreservesRelations
