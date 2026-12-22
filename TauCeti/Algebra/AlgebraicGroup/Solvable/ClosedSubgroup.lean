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

* `TauCeti.CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal_sup_eq_top_of_isIso`: a section of a
  homomorphism splits the Lie algebra into the kernel and the image of the section.
* `TauCeti.HopfIdeal.IsMaximalTorus.map_mkQuotient`: a maximal torus of `G` in `B` is a maximal
  torus of `B`.
* `TauCeti.HopfIdeal.unipotentRadical_eq_augmentation_of_groupLikeSpanned`: a diagonalizable
  closed subgroup has trivial unipotent radical.
* `TauCeti.HopfIdeal.disjoint_lieSubalgebra_unipotentRadical`: `Lie N ∩ Lie T = 0`.
* `TauCeti.HopfIdeal.lie_mem_lieSubalgebra_unipotentRadical`: `[Lie B, Lie N] ⊆ Lie N`.
* `TauCeti.HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadical_sup`: `Lie N + Lie T = Lie B`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- If a closed subgroup `T` of `G`, cut out by `J`, maps isomorphically to the target of a
homomorphism `G → Q`, given in coordinates by `ι`, then the Lie algebra of `G` is spanned by those
of the kernel and of `T`. -/
theorem CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal_sup_eq_top_of_isIso {k : Type u} [CommRing k]
    {Q G : CommHopfAlgCat.{u} k} (ι : Q ⟶ G) (J : HopfIdeal k G)
    [IsIso (ι ≫ CommHopfAlgCat.mkQuotient G J)] :
    ((kernelHopfIdeal ι).lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = ⊤ := by
  let q := CommHopfAlgCat.mkQuotient G J
  let e := asIso (ι ≫ q)
  rw [eq_top_iff]
  intro d _
  -- The tangent vector of `T` with the same image as `d` in the Lie algebra of `Q`.
  let t := derivationComp (B := k) q.hom (derivationComp (B := k) e.inv.hom
    (derivationComp (B := k) ι.hom d))
  have ht : t ∈ J.lieSubalgebra (B := k) := by
    rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range]
    exact ⟨_, J.quotientLieHom_apply _⟩
  have hιt : derivationComp (B := k) ι.hom t = derivationComp (B := k) ι.hom d := by
    have h : (e.inv.hom.comp (q.hom.comp ι.hom)) = BialgHom.id k _ :=
      congrArg CommHopfAlgCat.Hom.hom e.hom_inv_id
    have h' := derivationComp_derivationComp_eq_self_of_comp_eq_id (B := k) e.inv.hom
      (q.hom.comp ι.hom) h (derivationComp (B := k) ι.hom d)
    rwa [derivationComp_comp, LinearMap.comp_apply] at h'
  have hN : d - t ∈ (kernelHopfIdeal ι).lieSubalgebra (B := k) := by
    rw [lieSubalgebra_kernelHopfIdeal, LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker,
      derivationCompLieHom_apply, map_sub, hιt, sub_self]
  exact Submodule.mem_sup.mpr ⟨d - t, hN, t, ht, sub_add_cancel d t⟩

namespace HopfIdeal

open FiniteTypeCommHopfAlgCat

section Subgroup

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]

/-- A maximal torus of `G` contained in a closed subgroup `B` is a maximal torus of `B`. -/
theorem IsMaximalTorus.map_mkQuotient {B J : HopfIdeal k H} (hJ : IsMaximalTorus k H J)
    (hBJ : B ≤ J) :
    IsMaximalTorus k (CommHopfAlgCat.quotient H B) (J.map (CommHopfAlgCat.mkQuotient H B).hom) := by
  have hs := CommHopfAlgCat.mkQuotient_surjective H B
  have hcomap : (J.map (CommHopfAlgCat.mkQuotient H B).hom).comapOfSurjective _ hs = J :=
    comapOfSurjective_map_mkBialgHom hBJ
  have key (I : HopfIdeal k (CommHopfAlgCat.quotient H B)) :
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.quotient H B)) I) ↔
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k H) (I.comapOfSurjective _ hs)) :=
    (torusCommHopfAlgProperty k).prop_iff_of_iso (ObjectProperty.isoMk _
      ((CommHopfAlgCat.mkQuotient H B).quotientIsoOfSurjective hs I)).symm
  have hJ' := (isMaximalTorus_iff _ _ _).mp hJ
  refine (isMaximalTorus_iff _ _ _).mpr ⟨(key _).mpr (by rw [hcomap]; exact hJ'.1),
    fun I hI hIJ ↦ ?_⟩
  refine map_le_iff.mpr fun x hx ↦ ?_
  have h := hJ'.2 _ ((key I).mp hI) ((comapOfSurjective_mono _ hs hIJ).trans hcomap.le) hx
  exact (mem_comapOfSurjective ..).mp h

end Subgroup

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

private theorem lie_mem_map_of_mem_range {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') {K : LieSubalgebra R L}
    (hK : ∀ x y : L, y ∈ K → ⁅x, y⁆ ∈ K) {x y : L'} (hx : x ∈ f.range) (hy : y ∈ K.map f) :
    ⁅x, y⁆ ∈ K.map f := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨⁅x, y⁆, hK x y hy, f.map_lie x y⟩

omit [IsAlgClosed k] in
private theorem unipotentRadical_eq_comapOfSurjective (B : HopfIdeal k G) :
    B.unipotentRadical = (unipotentRadicalDefiningIdeal (quotient G B)).comapOfSurjective
      (CommHopfAlgCat.mkQuotient G.obj B).hom (CommHopfAlgCat.mkQuotient_surjective G.obj B) :=
  ext fun x ↦ (B.mem_unipotentRadical x).trans (mem_comapOfSurjective ..).symm

omit [IsAlgClosed k] in
private theorem lieSubalgebra_eq_range_mkQuotient (B : HopfIdeal k G) :
    B.lieSubalgebra (B := k) =
      (derivationCompLieHom (B := k) (CommHopfAlgCat.mkQuotient G.obj B).hom).range := by
  ext d
  simp only [lieSubalgebra_eq_range, LieHom.mem_range, quotientLieHom_apply,
    derivationCompLieHom_apply]
  rfl

omit [IsAlgClosed k] in
/-- The Lie algebra of the unipotent radical of a closed subgroup `B` is stable under brackets
with the Lie algebra of `B`. -/
theorem lie_mem_lieSubalgebra_unipotentRadical
    {x y : Derivation k G (Bialgebra.CounitAlgebra k G k)} (hx : x ∈ B.lieSubalgebra (B := k))
    (hy : y ∈ B.unipotentRadical.lieSubalgebra (B := k)) :
    ⁅x, y⁆ ∈ B.unipotentRadical.lieSubalgebra (B := k) := by
  rw [unipotentRadical_eq_comapOfSurjective, lieSubalgebra_comapOfSurjective] at hy ⊢
  rw [lieSubalgebra_eq_range_mkQuotient] at hx
  exact lie_mem_map_of_mem_range _ (fun x _ hy ↦
    (isNormal_unipotentRadicalDefiningIdeal _).lie_mem_lieSubalgebra x hy) hx hy

variable [CharZero k]

/-- **The Lie algebra of a connected solvable group is spanned by those of its unipotent radical
and of a maximal torus.** -/
theorem IsMaximalTorus.lieSubalgebra_unipotentRadicalDefiningIdeal_sup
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
theorem IsMaximalTorus.lieSubalgebra_unipotentRadical_sup
    [ConnectedSpace (PrimeSpectrum (quotient G B))]
    [Group.IsSolvable (WithConv (quotient G B →ₐ[k] k))] (hJ : IsMaximalTorus k G.obj J)
    (hBJ : B ≤ J) :
    (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = (B.lieSubalgebra (B := k)).toSubmodule := by
  have h := (hJ.map_mkQuotient hBJ).lieSubalgebra_unipotentRadicalDefiningIdeal_sup
    (G := quotient G B)
  have hJ' : (J.map (CommHopfAlgCat.mkQuotient G.obj B).hom).comapOfSurjective _
    (CommHopfAlgCat.mkQuotient_surjective G.obj B) = J := comapOfSurjective_map_mkBialgHom hBJ
  conv_lhs => rw [← hJ']
  rw [unipotentRadical_eq_comapOfSurjective, lieSubalgebra_comapOfSurjective,
    lieSubalgebra_comapOfSurjective, LieSubalgebra.map_toSubmodule, LieSubalgebra.map_toSubmodule,
    ← Submodule.map_sup, h, Submodule.map_top, lieSubalgebra_eq_range_mkQuotient,
    LieHom.range_toSubmodule]

end HopfIdeal

end TauCeti
