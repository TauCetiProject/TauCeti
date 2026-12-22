/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.Algebra.MonoidAlgebra.TensorProduct

/-!
# Central character idempotents of external tensor products

The group-algebra element attached to an external tensor product factors under
`MonoidAlgebra.tensorEquiv`. In particular, if the retained irreducible labels of a product group
form a Cartesian product, its central projector is the tensor of the two separate projectors.
This lets estimates for the two projections be applied separately.

The application to sums of good label projectors appears in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New),
`UpperBound/Objects/LabelsAndIndexTypes.lean` (`New.Data.e₀`) and
`Spanning/SecondMoment/SpanningTheorem.lean` (`New.Data.bad_types_rare`).
-/

public section

open scoped MonoidAlgebra TensorProduct
open TauCeti.Representation (primitiveCentralIdempotent primitiveCentralIdempotent_coeff)

namespace Representation

variable {k G H : Type*} [Field k] [Group G] [Group H] [Fintype G] [Fintype H]

/-- The central character element of an external tensor product is the tensor of the
central character elements of its factors. No irreducibility or invertibility of the group
orders is needed for this identity of character formulas. -/
theorem primitiveCentralIdempotent_externalTensor {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k H W) :
    primitiveCentralIdempotent (ρ.externalTensor σ) =
      MonoidAlgebra.tensorEquiv k
        (primitiveCentralIdempotent ρ ⊗ₜ[k] primitiveCentralIdempotent σ) := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  simp only [MonoidAlgebra.coeff_tensorEquiv_tmul, primitiveCentralIdempotent_coeff,
    char_externalTensor, Nat.card_prod, Nat.cast_mul, mul_inv, Prod.fst_one, Prod.snd_one,
    Prod.fst_inv, Prod.snd_inv]
  ring

/-- Summing the central character elements over a rectangle of representation labels gives the
external product of the two separate sums. For families of pairwise nonisomorphic irreducible
complex representations this computes the projector retaining the selected pairs. -/
theorem sum_primitiveCentralIdempotent_externalTensor {ι κ : Type*} {V : ι → Type*} {W : κ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, FiniteDimensional k (W j)]
    (ρ : ∀ i, Representation k G (V i)) (σ : ∀ j, Representation k H (W j))
    (s : Finset ι) (t : Finset κ) :
    (∑ p ∈ s ×ˢ t, primitiveCentralIdempotent ((ρ p.1).externalTensor (σ p.2))) =
      MonoidAlgebra.tensorEquiv k
        ((∑ i ∈ s, primitiveCentralIdempotent (ρ i)) ⊗ₜ[k]
          (∑ j ∈ t, primitiveCentralIdempotent (σ j))) := by
  simp only [Finset.sum_product_right, primitiveCentralIdempotent_externalTensor,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]

end Representation
