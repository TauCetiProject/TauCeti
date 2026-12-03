/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic

/-!
# Finite projective modules over a local ring

For the local `K₀` calculation, `FiniteProjectiveModules.exists_linearEquiv_fin_free_of_isLocalRing`
combines `Module.free_of_flat_of_isLocalRing` with invariance of `Module.finrank` under base change
of a free module to the residue field.
-/

public section

open scoped TensorProduct

namespace TauCeti.FiniteProjectiveModules

/-- Over a commutative local ring `R`, a finite flat module `M` is linearly equivalent to a
finite free module indexed by the dimension of `M` after tensoring with the residue field.
The equivalence is not canonical: it requires a choice of basis of `M`.
See Weibel, *The K-book*, Chapter I, Lemma 2.2. -/
theorem exists_linearEquiv_fin_free_of_isLocalRing {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] :
    Nonempty (M ≃ₗ[R] (Fin (Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] M)) → R)) := by
  have : Module.Free R M := Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank R M = Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] M) := Module.finrank_baseChange.symm
  exact ⟨(Module.finBasisOfFinrankEq R M hrank).equivFun⟩

end TauCeti.FiniteProjectiveModules
