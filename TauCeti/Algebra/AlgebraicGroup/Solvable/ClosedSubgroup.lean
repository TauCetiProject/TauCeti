/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable
import TauCeti.Algebra.Lie.Basic

/-!
# Connected solvable closed subgroups containing a maximal torus

Let `B` be a closed subgroup of an affine group `G` over an algebraically closed field, and let `T`
be a maximal torus of `G` contained in `B`. Then `T` is a maximal torus of `B`. When `B` is
connected and solvable and the characteristic is zero, `B` is the semidirect product of its
unipotent radical `N` and `T`. This file records what this says about the Lie algebras of `N`, `T`
and `B` inside `Lie G`: `Lie B` is the direct sum of `Lie N` and `Lie T`, and `Lie N` is stable
under brackets with `Lie B`.

## Main declarations

* `TauCeti.HopfIdeal.unipotentRadical_eq_augmentation_of_groupLikeSpanned`: a diagonalizable
  closed subgroup has trivial unipotent radical.
* `TauCeti.HopfIdeal.disjoint_lieSubalgebra_unipotentRadical`: `Lie N ∩ Lie T = 0`.
* `TauCeti.HopfIdeal.lie_mem_lieSubalgebra_unipotentRadical`: `[Lie B, Lie N] ⊆ Lie N`.
* `TauCeti.HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra`:
  `Lie N + Lie T = Lie B`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace HopfIdeal

open FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B J : HopfIdeal k G}

/-- **A diagonalizable closed subgroup has trivial unipotent radical.** -/
theorem unipotentRadical_eq_augmentation_of_groupLikeSpanned
    (hB : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G B)) :
    B.unipotentRadical = augmentation k G := by
  rw [← sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent G hB
    B.smoothUnipotent_unipotentRadical, sup_eq_right.mpr B.le_unipotentRadical]

/-- The Lie algebras of the unipotent radical of a closed subgroup and of a diagonalizable closed
subgroup meet trivially. -/
theorem disjoint_lieSubalgebra_unipotentRadical (B : HopfIdeal k G)
    (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J)) :
    Disjoint (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule
      (J.lieSubalgebra (B := k)).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro d hdN hdJ
  have h := (mem_lieSubalgebra_sup_iff J B.unipotentRadical d).mpr ⟨hdJ, hdN⟩
  rwa [sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent G hJ
    B.smoothUnipotent_unipotentRadical, lieSubalgebra_augmentation, LieSubalgebra.mem_bot] at h

omit [IsAlgClosed k] in
/-- The Lie algebra of the unipotent radical of a closed subgroup `B` is stable under brackets
with the Lie algebra of `B`. -/
theorem lie_mem_lieSubalgebra_unipotentRadical
    {x y : Derivation k G (Bialgebra.CounitAlgebra k G k)} (hx : x ∈ B.lieSubalgebra (B := k))
    (hy : y ∈ B.unipotentRadical.lieSubalgebra (B := k)) :
    ⁅x, y⁆ ∈ B.unipotentRadical.lieSubalgebra (B := k) := by
  rw [unipotentRadical_def] at hy ⊢
  rw [← kerOfSurjective_mkBialgHom B] at hx
  exact (isNormal_unipotentRadicalDefiningIdeal _).lie_mem_lieSubalgebra_comapOfSurjective _ _ hx hy

variable [CharZero k]

/-- **The Lie algebra of a connected solvable group is spanned by those of its unipotent radical
and of a maximal torus.** -/
theorem IsMaximalTorus.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top
    [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] (hJ : IsMaximalTorus k G.obj J) :
    ((unipotentRadicalDefiningIdeal G).lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = ⊤ := by
  have := isMaximalTorus_iff_isIso.mp hJ
  have h := CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal_sup_eq_top_of_isIso
    (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G)) J
  rwa [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι] at h

/-- **The Lie algebra of a connected solvable closed subgroup is spanned by those of its
unipotent radical and of a maximal torus.** -/
theorem IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra
    [ConnectedSpace (PrimeSpectrum (quotient G B))]
    [Group.IsSolvable (WithConv (quotient G B →ₐ[k] k))] (hJ : IsMaximalTorus k G.obj J)
    (hBJ : B ≤ J) :
    (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = (B.lieSubalgebra (B := k)).toSubmodule := by
  have h := (IsMaximalTorus.map_of_le (H := G) hJ
    hBJ).lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top (G := quotient G B)
  rw [← CommHopfAlgCat.hom_mkQuotient] at h
  have hJ' : (J.map (CommHopfAlgCat.mkQuotient G.obj B).hom).comapOfSurjective _
    (CommHopfAlgCat.mkQuotient_surjective G.obj B) = J := comapOfSurjective_map_mkBialgHom hBJ
  conv_lhs => rw [← hJ']
  rw [unipotentRadical_def, lieSubalgebra_comapOfSurjective,
    lieSubalgebra_comapOfSurjective, LieSubalgebra.map_toSubmodule, LieSubalgebra.map_toSubmodule,
    ← Submodule.map_sup, h, Submodule.map_top, ← LieHom.range_toSubmodule,
    CommHopfAlgCat.hom_mkQuotient, ← lieSubalgebra_kerOfSurjective _
      (Bialgebra.Quotient.mkBialgHom_surjective B.toIdeal), kerOfSurjective_mkBialgHom]

end HopfIdeal

end TauCeti
