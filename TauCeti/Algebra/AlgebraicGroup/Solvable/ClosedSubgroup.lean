/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.Lie.Basic

/-!
# Connected solvable closed subgroups containing a maximal torus

Let `B` be a closed subgroup of an affine group `G` over an algebraically closed field, and let `T`
be a maximal torus of `G` contained in `B`. Then `T` is a maximal torus of `B`. When `B` is
smooth, connected and solvable, `B` is the semidirect product of its
unipotent radical `N` and `T`. This file records what this says about the Lie algebras of `N`, `T`
and `B` inside `Lie G`: `Lie B` is spanned by `Lie N` and `Lie T`. These two meet trivially by
`TauCeti.HopfIdeal.disjoint_lieSubalgebra_unipotentRadical`, so the sum is direct.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top`:
  `Lie N + Lie T = Lie G` when `G` itself is smooth, connected and solvable.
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

/-- **The Lie algebra of a smooth connected solvable group is spanned by those of its unipotent
radical and of a maximal torus.** -/
theorem IsMaximalTorus.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top
    [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] (hJ : IsMaximalTorus k G.obj J) :
    ((unipotentRadicalDefiningIdeal G).lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = ⊤ := by
  have := isMaximalTorus_iff_isIso.mp hJ
  have h := (CommHopfAlgCat.coinvariantsι
    (isNormal_unipotentRadicalDefiningIdeal G)).lieSubalgebra_kernelHopfIdeal_sup_eq_top_of_isIso J
  rwa [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι] at h

/-- **The Lie algebra of a smooth connected solvable closed subgroup is spanned by those of its
unipotent radical and of a maximal torus.** -/
theorem IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra
    [IsReduced (quotient G B)] [ConnectedSpace (PrimeSpectrum (quotient G B))]
    [Group.IsSolvable (WithConv (quotient G B →ₐ[k] k))] (hJ : IsMaximalTorus k G.obj J)
    (hBJ : B ≤ J) :
    (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = (B.lieSubalgebra (B := k)).toSubmodule := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal
  have hπ : Function.Surjective π := Bialgebra.Quotient.mkBialgHom_surjective B.toIdeal
  -- The three Lie algebras are images under the differential of the inclusion of `B`.
  have hN : B.unipotentRadical.lieSubalgebra (B := k) =
      ((unipotentRadicalDefiningIdeal (quotient G B)).lieSubalgebra (B := k)).map
        (derivationCompLieHom (B := k) π) := by
    rw [unipotentRadical_def, lieSubalgebra_comapOfSurjective, CommHopfAlgCat.hom_mkQuotient]
  have hT : J.lieSubalgebra (B := k) =
      ((J.map π).lieSubalgebra (B := k)).map (derivationCompLieHom (B := k) π) := by
    rw [← lieSubalgebra_comapOfSurjective _ π hπ, comapOfSurjective_map_mkBialgHom hBJ]
  have hB : B.lieSubalgebra (B := k) = (derivationCompLieHom (B := k) π).range := by
    rw [← π.lieSubalgebra_kerOfSurjective hπ, kerOfSurjective_mkBialgHom]
  have h := (IsMaximalTorus.map_of_le (H := G) hJ
    hBJ).lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top (G := quotient G B)
  rw [hN, hT, hB, LieSubalgebra.map_toSubmodule, LieSubalgebra.map_toSubmodule,
    ← Submodule.map_sup, h, Submodule.map_top, LieHom.range_toSubmodule]

end HopfIdeal

end TauCeti
