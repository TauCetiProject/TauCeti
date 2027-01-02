/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.ChevalleyInvolution.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.ScalarConjugation
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.Pinning.QuasiSplit
import TauCeti.Algebra.AlgebraicGroup.Pinning.ChevalleyInvolution.Existence

/-!
# The Chevalley involution of a quasi-split group

Let `G` be a smooth affine group over a field `k`, and let `P` be a pinning of `G_L`, where `L` is
an extension of `k` of characteristic zero in which `k` is the fixed field of the automorphisms. The
pinning is stable if its conjugate by every automorphism of `L` over `k` is one of its reindexings.
A Borel subgroup over `k` that contains a maximal torus over `k` gives a stable pinning over a
finite Galois extension that splits the torus
(`TauCeti.HopfIdeal.IsBorel.exists_pinning_scalarConj_eq_reindex`).

The Chevalley involution of `(G_L, P)` exists and is unique
(`TauCeti.Pinning.existsUnique_isChevalleyInvolution`), so for a stable pinning it is fixed by the
automorphisms of `L` over `k`, and it is defined over `k`. The result is an involution `θ` of `G`
over `k` with `θ(t) = t⁻¹` for every point `t` of the maximal torus. No assumption is made on the
action of the Galois group on the simple roots, and `G` need not be semisimple. The
anti-automorphism `g ↦ θ(g)⁻¹` fixes the torus, as is needed for Gelfand's trick.

## Main definitions

* `TauCeti.Pinning.IsChevalleyInvolution.descend`: the involution of `G` over `k`.

## Main results

* `TauCeti.Pinning.IsChevalleyInvolution.scalarConj`: the conjugate of a Chevalley involution is one
  for the conjugate pinning.
* `TauCeti.Pinning.IsChevalleyInvolution.scalarConjIso_eq_self`: the Chevalley involution of a
  stable pinning is stable.
* `TauCeti.Pinning.IsChevalleyInvolution.mapIso_descend`,
  `TauCeti.Pinning.IsChevalleyInvolution.baseChangeMap_descend_hom`,
  `TauCeti.Pinning.IsChevalleyInvolution.baseChangeMap_descend_inv`,
  `TauCeti.Pinning.IsChevalleyInvolution.eq_descend_iff`,
  `TauCeti.Pinning.IsChevalleyInvolution.symm_descend` and
  `TauCeti.Pinning.IsChevalleyInvolution.mapDomain_descend`: the descended automorphism is
  characterized by its base change, it is an involution, and it inverts the torus.
* `TauCeti.HopfIdeal.IsBorel.exists_iso_symm_eq_and_mapDomain_eq_inv`: a quasi-split reductive group
  has an involution over `k` that inverts a given maximal torus of a Borel subgroup.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v

namespace Pinning.IsChevalleyInvolution

section Conjugate

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {θ : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H}

/-- **The conjugate of a Chevalley involution** by an automorphism `σ` of the base is a Chevalley
involution for the conjugate pinning, in every characteristic. -/
theorem scalarConj [ConnectedSpace (PrimeSpectrum L)]
    {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r} (hθ : P.IsChevalleyInvolution θ)
    (σ : L ≃ₐ[k] L) :
    (P.scalarConj σ).IsChevalleyInvolution (CommHopfAlgCat.scalarConjIso σ θ) := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  have hσ : (algebraMap L L).FaithfullyFlat := .of_bijective σ.bijective
  have := RingHom.faithfullyFlat_algebraMap_iff.mp hσ
  have h := (hθ.baseChange_of_faithfullyFlat L).comapOfIso
    (CommHopfAlgCat.baseChangeTowerIso k L H).symm
  rwa [← scalarConj_eq_comapOfIso_baseChange, ← Iso.trans_assoc,
    CommHopfAlgCat.baseChangeTowerIso_symm_trans_mapIso, Iso.trans_assoc, Iso.self_symm_id,
    Iso.trans_refl] at h

/-- **The Chevalley involution of a stable pinning is stable.** If the conjugate of a pinning by `σ`
is one of its reindexings, then `σ` fixes its Chevalley involution, over a domain of characteristic
zero. -/
theorem scalarConjIso_eq_self [IsDomain L] [CharZero L]
    {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r} (hθ : P.IsChevalleyInvolution θ)
    {σ : L ≃ₐ[k] L} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hP : P.scalarConj σ = P.reindex φ) :
    CommHopfAlgCat.scalarConjIso σ θ = θ :=
  (hP ▸ hθ.scalarConj σ).unique (hθ.reindex φ)

end Conjugate

section Descent

variable {k L : Type u} [Field k] [Field L] [CharZero L] [Algebra k L]
  [Algebra.IsInvariant k L (L ≃ₐ[k] L)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
  {θ : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H}

/-- **The Chevalley involution of a quasi-split group.** Let `k` be the fixed field of the
automorphisms of `L` over `k`, and let `P` be a pinning of `G_L` which is stable under all of them.
Then the Chevalley involution of `(G_L, P)` is defined over `k`, and this is the automorphism of `G`
that it comes from. -/
noncomputable def descend (hθ : P.IsChevalleyInvolution θ)
    (hP : ∀ σ : L ≃ₐ[k] L, ∃ φ, P.scalarConj σ = P.reindex φ) : H ≅ H :=
  CommHopfAlgCat.galoisDescendIso θ fun σ ↦ by
    obtain ⟨φ, hφ⟩ := hP σ
    simpa using congrArg (·.hom.hom) (hθ.scalarConjIso_eq_self hφ)

variable (hθ : P.IsChevalleyInvolution θ)
  (hP : ∀ σ : L ≃ₐ[k] L, ∃ φ, P.scalarConj σ = P.reindex φ)

/-- The base change of the descended involution is the Chevalley involution over `L`. -/
@[simp]
theorem mapIso_descend :
    (CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso (hθ.descend hP) = θ :=
  CommHopfAlgCat.mapIso_galoisDescendIso _ _

/-- The base change of the homomorphism of the descended involution. -/
@[simp]
theorem baseChangeMap_descend_hom :
    CommHopfAlgCat.baseChangeMap (K := L) (hθ.descend hP).hom = θ.hom :=
  CommHopfAlgCat.baseChangeMap_galoisDescendIso_hom _ _

/-- The base change of the inverse of the descended involution. -/
@[simp]
theorem baseChangeMap_descend_inv :
    CommHopfAlgCat.baseChangeMap (K := L) (hθ.descend hP).inv = θ.inv :=
  CommHopfAlgCat.baseChangeMap_galoisDescendIso_inv _ _

/-- The descended involution is the only automorphism of `G` whose base change is the Chevalley
involution over `L`. -/
theorem eq_descend_iff {η : H ≅ H} :
    η = hθ.descend hP ↔ (CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso η = θ :=
  CommHopfAlgCat.eq_galoisDescendIso_iff

/-- The descended involution is an involution. -/
@[simp]
theorem symm_descend : (hθ.descend hP).symm = hθ.descend hP :=
  (hθ.eq_descend_iff hP).mpr <| by
    rw [Functor.mapIso_symm, mapIso_descend, hθ.symm_eq]

/-- **The descended involution inverts the torus.** Let `I` define a closed subgroup `T` of `G` over
`k` such that `T_L` is the torus of the pinning. Then the descended involution is `t ↦ t⁻¹` on the
points of `T` with values in every `k`-algebra. -/
theorem mapDomain_descend {I : HopfIdeal k H}
    (hI : P.torus.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)
    {A : Type*} [CommRing A] [Algebra k A] {g : WithConv (H →ₐ[k] A)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k A)) :
    BialgHom.mapDomain (hθ.descend hP).hom.hom g = g⁻¹ := by
  -- The universal point of the split torus over `L` is inverted.
  have ht (x : L ⊗[k] H) : P.torus.coordinateMap.hom (θ.hom.hom x) =
      P.torus.coordinateMap.hom (HopfAlgebra.antipode L x) := by
    have h := congrArg (fun t ↦ t.ofConv x) (hθ.mapDomain_torus (WithConv.toConv (AlgHom.id L _)))
    simpa [WithConv.algHom_inv_def] using h
  -- So `θ h - S h` vanishes on `T`, which can be checked over `L`.
  have hmem (h : H) : (hθ.descend hP).hom.hom h - HopfAlgebra.antipode k h ∈ I := by
    have hd : θ.hom.hom ((1 : L) ⊗ₜ[k] h) = 1 ⊗ₜ (hθ.descend hP).hom.hom h := by
      rw [← hθ.baseChangeMap_descend_hom hP, CommHopfAlgCat.baseChangeMap_apply_tmul]
    rw [← CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal_iff (K := L), ← hI,
      SplitMaximalTorus.mem_definingIdeal, TensorProduct.tmul_sub, map_sub, sub_eq_zero, ← hd, ht,
      TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
      HopfAlgebra.antipode_one]
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  have h0 := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I (.of k A) g).mp hg _ (hmem h)
  rw [map_sub, sub_eq_zero] at h0
  exact (BialgHom.mapDomain_apply_apply _ g h).trans
    (h0.trans (WithConv.algHom_inv_apply g h).symm)

end Descent

end Pinning.IsChevalleyInvolution

/-- **A quasi-split reductive group has an involution over `k` that inverts a maximal torus.** Let
`G` be a reductive group over a field `k` of characteristic zero, with a Borel subgroup `B` over `k`
containing a closed subgroup `S` over `k`, defined by `I`. Let `L` be a finite Galois extension of
`k` over which `S` is the torus of a split maximal torus `T` of `G_L`. Then `G` has an automorphism
`θ` over `k` with `θ⁻¹ = θ` and `θ(g) = g⁻¹` for all points `g` of `S` with values in
`k`-algebras. -/
theorem HopfIdeal.IsBorel.exists_iso_symm_eq_and_mapDomain_eq_inv {k L : Type u} [Field k]
    [CharZero k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) {B I : HopfIdeal k H}
    (hB : B.IsBorel k H) (hBI : B ≤ I) {r : ℕ}
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
    (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :
    ∃ θ : H ≅ H, θ.symm = θ ∧ ∀ (A : Type v) [CommRing A] [Algebra k A],
      ∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k A),
        BialgHom.mapDomain θ.hom.hom g = g⁻¹ := by
  have := hH.smooth
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨P, rfl, -, hP⟩ := hB.exists_pinning_scalarConj_eq_reindex hH hBI T hT
  obtain ⟨θ, hθ, -⟩ := P.existsUnique_isChevalleyInvolution
  have hP' (σ : L ≃ₐ[k] L) : ∃ φ, P.scalarConj σ = P.reindex φ := ⟨_, hP σ⟩
  exact ⟨hθ.descend hP', hθ.symm_descend hP', fun A _ _ g hg ↦ hθ.mapDomain_descend hP' hT hg⟩

end TauCeti
