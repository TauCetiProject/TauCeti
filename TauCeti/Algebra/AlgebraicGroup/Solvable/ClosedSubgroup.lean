/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.Lie.Basic

/-!
# Connected solvable closed subgroups and their diagonalizable subgroups

Let `B` be a closed subgroup of an affine group `G` over an algebraically closed field, and let `T`
be a maximal torus of `G` contained in `B`. Then `T` is a maximal torus of `B`. When `B` is
smooth, connected and solvable, `B` is the semidirect product of its
unipotent radical `N` and `T`. This file records what this says about the Lie algebras of `N`, `T`
and `B` inside `Lie G`: `Lie B` is spanned by `Lie N` and `Lie T`. These two meet trivially by
`TauCeti.HopfIdeal.disjoint_lieSubalgebra_unipotentRadical`, so the sum is direct.

Let now `D` be a diagonalizable closed subgroup of `B`. A rational point of `B` that
normalizes `D` centralizes it: every function on `D` extends to a class function on `B`, because `B`
modulo its unipotent radical is commutative.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top`:
  `Lie N + Lie T = Lie G` when `G` itself is smooth, connected and solvable.
* `TauCeti.HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra`:
  `Lie N + Lie T = Lie B`.
* `BialgHom.mem_centralizerPointsSubgroup_of_conjugate_eq_self_of_mem_quotientPointsSubgroup`:
  `N_B(D) = Z_B(D)` on rational points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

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

namespace BialgHom

open TauCeti

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {X : Type*} [CommGroup X]

/-- **A rational point of a connected solvable subgroup that normalizes a diagonalizable subgroup
centralizes it.** Here `B` is a smooth connected solvable subgroup, for instance a Borel subgroup,
of an affine group of finite type over an algebraically closed field, and `B` contains the closed
subgroup `D(X)`, for instance a maximal torus. So `N_B(D(X)) = Z_B(D(X))` on rational points. -/
theorem mem_centralizerPointsSubgroup_of_conjugate_eq_self_of_mem_quotientPointsSubgroup
    {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBπ : B ≤ HopfIdeal.kerOfSurjective π hπ) {n : WithConv (H →ₐ[k] k)}
    (hnπ : (HopfIdeal.kerOfSurjective π hπ).conjugate n = HopfIdeal.kerOfSurjective π hπ)
    (hnB : n ∈ CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) :
    n ∈ π.centralizerPointsSubgroup (CommAlgCat.of k k) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B
  have : IsReduced Q := isReduced_of_smoothCommHopfAlgProperty hB.smooth
  have : ConnectedSpace (PrimeSpectrum Q) := hB.geometricallyConnected.connectedSpace
  have : Group.IsSolvable (WithConv (Q →ₐ[k] k)) := hB.geometricallySolvable.isSolvable
  let q : H →ₐc[k] Q := Bialgebra.Quotient.mkBialgHom B.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective (R := k) B.toIdeal
  let πB : Q →ₐc[k] MonoidAlgebra k X := Bialgebra.Quotient.liftBialgHom B.toIdeal π
    fun x hx ↦ (HopfIdeal.mem_kerOfSurjective π hπ).mp (hBπ hx)
  have hπq (y : H) : πB (q y) = π y := by
    rw [Bialgebra.Quotient.mkBialgHom_apply]
    exact Bialgebra.Quotient.liftBialgHom_mk B.toIdeal π _ y
  have hπB : Function.Surjective πB := .of_comp (g := q) (by simpa only [Function.comp_def, hπq])
  obtain ⟨m, hmn⟩ := hnB
  obtain rfl : BialgHom.mapDomain q m = n := by
    rw [← hmn, CommHopfAlgCat.coe_quotientPointsHom, CommHopfAlgCat.hom_mkQuotient]
  lift BialgHom.mapDomain q m to π.normalizerPoints hπ using
    (mem_normalizerPoints ..).mpr hnπ with g hgm
  have hg := normalizerCharacterHom_comp π hπ g⁻¹
  rw [InvMemClass.coe_inv, inv_inv, hgm] at hg
  rw [hgm]
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker ..).mpr <|
    (centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq _ _).mpr
      (AlgHom.ext fun x ↦ ?_)
  -- Replace `x` by a function `y` with the same restriction to `D(X)`, whose restriction to `B` is
  -- a class function.
  have hspan : DiagonalizableGroup.groupLikeSpannedProperty k
      (FiniteTypeCommHopfAlgCat.quotient Q (HopfIdeal.kerOfSurjective πB hπB)) :=
    (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mpr <|
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
        (HopfIdeal.kerLiftBialgEquiv πB hπB).toCoalgEquiv).mpr
          (MonoidAlgebra.groupLikeSetSpan_eq_top k X)
  obtain ⟨c, hc, hcx⟩ :=
    HopfIdeal.exists_mem_classFunctions_sub_mem_of_groupLikeSpanned hspan (q x)
  rw [HopfIdeal.mem_kerOfSurjective, map_sub, hπq, sub_eq_zero] at hcx
  obtain ⟨y, rfl⟩ := hq c
  have hgz (z : H) : π (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) z) =
      MonoidAlgebra.domCongr k k (normalizerCharacterHom π hπ g⁻¹) (π z) := by
    simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.coe_toAlgHom] using
      DFunLike.congr_fun hg z
  have hm : q (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) y) =
      HopfAlgebra.pointConjugationAlgHom m (q y) := by
    simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom] using
      DFunLike.congr_fun (comp_pointConjugationAlgHom_mapDomain q m) y
  -- Conjugation by `n` acts on `D(X)` through its characters, and fixes the restriction of `y`.
  rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom]
  calc π (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) x)
      = π (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) y) := by
        rw [hgz, hgz, ← hπq y, hcx]
    _ = πB (HopfAlgebra.pointConjugationAlgHom m (q y)) := by rw [← hm, hπq]
    _ = π x := by rw [HopfAlgebra.pointConjugationAlgHom_apply_of_mem_classFunctions hc, hcx]

end BialgHom
