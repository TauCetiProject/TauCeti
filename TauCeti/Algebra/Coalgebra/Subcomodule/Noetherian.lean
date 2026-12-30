/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Coalgebra.Subcomodule.Core
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Finite subcomodules over a noetherian ring

Over a noetherian ring `R`, a comodule `M` over a flat `R`-coalgebra `C` is the directed union of
its finitely generated subcomodules. For a vector `m`, write its coaction as a finite sum
`∑ mᵢ ⊗ cᵢ` and let `P` be the submodule spanned by the `mᵢ`. The coaction of `m` then lies in the
image of `P ⊗ C`, so over a flat coalgebra `m` lies in the core of `P`, the largest subcomodule
contained in `P` (`TauCeti.Subcomodule.exists_fg_mem_core`). That core is a submodule
of the finitely generated module `P`, hence finitely generated since `R` is noetherian.

This is the analogue, for flat coalgebras over a noetherian ring, of
`TauCeti.Subcomodule.exists_finite_subcomodule_mem`, which assumes instead that `C` is
projective and needs no noetherian hypothesis. In particular it applies to the coordinate Hopf
algebra of a flat affine group scheme over a noetherian ring, for instance over `ℤ`.

## Main declarations

* `TauCeti.Subcomodule.exists_finite_subcomodule_mem_of_flat`: every vector lies in a finitely
  generated subcomodule.
* `TauCeti.Subcomodule.exists_finite_subcomodule_of_fg_of_flat`: every finitely generated
  submodule lies in a finitely generated subcomodule.
* `TauCeti.Subcomodule.exists_finite_le_span_eq_top`: a comodule that is also a finitely generated
  module over a semiring `A` is spanned over `A` by a finitely generated subcomodule.
* `TauCeti.Subcomodule.sSup_finiteSubcomodules_eq_top_of_flat`: the finitely generated
  subcomodules have supremum `⊤`.
* `TauCeti.Subcomodule.exists_finite_coact_mem_range_lTensor`: the coefficients of a finitely
  generated comodule lie in a finitely generated subcomodule of the regular comodule.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5, Proposition 2 and its Corollary.
-/

public section

namespace TauCeti

namespace Subcomodule

universe u v w

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommRing R] [IsNoetherianRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Over a noetherian ring, every vector of a comodule over a flat coalgebra lies in a
subcomodule that is finitely generated as a module. -/
theorem exists_finite_subcomodule_mem_of_flat (m : M) :
    ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧ m ∈ N := by
  obtain ⟨P, hP, hmP⟩ := exists_fg_mem_core R C m
  refine ⟨core P, ?_, hmP⟩
  -- Finite modules over a noetherian ring are noetherian once `M` is seen as an additive group,
  -- which its module structure over the ring `R` allows.
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  exact Module.Finite.of_injective (Submodule.inclusion (core_toSubmodule_le P))
    (Submodule.inclusion_injective _)

/-- Over a noetherian ring, every finitely generated submodule of a comodule over a flat
coalgebra lies in a finitely generated subcomodule. -/
theorem exists_finite_subcomodule_of_fg_of_flat (P : Submodule R M) (hP : P.FG) :
    ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧ P ≤ N.toSubmodule :=
  exists_finite_subcomodule_of_fg_of_exists_mem exists_finite_subcomodule_mem_of_flat P hP

/-- **Finitely generated spanning subcomodules.** Let `C` be a flat coalgebra over a noetherian ring
`R`, and `M` a `C`-comodule that is also a finitely generated module over a semiring `A`. Every
finitely generated `R`-submodule `P` of `M` is contained in a subcomodule of `M` that is finitely
generated over `R` and spans `M` over `A`. For a comodule over `A ⊗[R] C`, use the structure
`TauCeti.Comodule.restrictScalars`. -/
theorem exists_finite_le_span_eq_top {A : Type*} [Semiring A] [Module A M] [Module.Finite A M]
    {P : Submodule R M} (hP : P.FG) :
    ∃ L : Subcomodule R C M, Module.Finite R L.toSubmodule ∧ P ≤ L.toSubmodule ∧
      Submodule.span A (L : Set M) = ⊤ :=
  exists_finite_le_span_eq_top_of_exists_mem exists_finite_subcomodule_mem_of_flat hP

/-- Over a noetherian ring, the finitely generated subcomodules of a comodule over a flat
coalgebra have supremum `⊤`. -/
@[simp]
theorem sSup_finiteSubcomodules_eq_top_of_flat :
    sSup (finiteSubcomodules (R := R) (C := C) (M := M)) = ⊤ :=
  sSup_finiteSubcomodules_eq_top_of_exists_mem exists_finite_subcomodule_mem_of_flat

/-- Over a noetherian ring, the coaction of a finitely generated comodule `M` over a flat
coalgebra `C` takes values in `M ⊗ N` for a finitely generated subcomodule `N` of the regular
comodule `C`: the coefficients of `M` lie in `N`. -/
theorem exists_finite_coact_mem_range_lTensor [Module.Finite R M] :
    ∃ N : Subcomodule R C C, Module.Finite R N.toSubmodule ∧ ∀ m : M,
      Comodule.coact (R := R) (C := C) (M := M) m ∈
        LinearMap.range (N.toSubmodule.subtype.lTensor M) := by
  obtain ⟨Q, hQ, hMQ⟩ :=
    (Comodule.coact (R := R) (C := C) (M := M)).exists_fg_forall_mem_range_lTensor
  obtain ⟨N, hN, hQN⟩ := exists_finite_subcomodule_of_fg_of_flat (C := C) Q hQ
  exact ⟨N, hN, fun m ↦ TensorProduct.range_map_mono le_rfl (by simpa using hQN) (hMQ m)⟩

end Subcomodule

end TauCeti
