/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Borel
import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.SplittingField
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Rational
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.LinearAlgebra.RootSystem.Weyl.PositiveSystem

/-!
# Splitting fields and the Galois action on the based root datum

Let `G` be a reductive group over a field `k` with absolute root data `D`, and let `T` be the torus
of `D`. The absolute Galois group acts on the root datum of `T`, and, after correction by the Weyl
group, on the based root datum. This file relates the kernels of both actions to the fields over
which `T` and `G` split.

* `T` splits over an extension `K` of `k` in the algebraic closure exactly when the automorphisms
  fixing `K` act trivially on the root datum of `T`.
* If `G` has any split maximal torus over `K`, then the automorphisms fixing `K` act trivially on
  the based root datum. The torus `T` need not split over `K`: the automorphisms fixing `K` act on
  its characters through the Weyl group.
* Suppose that `k` has characteristic zero and that `T` lies in a Borel subgroup over `k`. Then the
  action on the root datum of `T` preserves the positive system of this Borel subgroup, so it is
  conjugate under the Weyl group to the action on the based root datum. Both actions have the same
  kernel, and the converse of the previous statement holds.

Without a Borel subgroup over `k` the converse fails: for an inner form of a split group the action
on the based root datum is trivial.

## Main results

* `TauCeti.AbsoluteRootData.splitTorus_baseChange_iff_forall_torusGaloisAction_eq_one`: the
  splitting fields of the torus.
* `TauCeti.AbsoluteRootData.galoisAction_eq_one_of_splitMaximalTorus`: the automorphisms fixing a
  splitting field of the group act trivially on the based root datum.
* `TauCeti.AbsoluteRootData.exists_weylGroup_forall_galoisAction_eq_conj`: for a torus in a Borel
  subgroup over `k`, one element of the Weyl group conjugates the action on the root datum of the
  torus to the action on the based root datum.
* `TauCeti.AbsoluteRootData.ker_galoisAction_eq_ker_torusGaloisAction`: the two actions have the
  same kernel.
* `TauCeti.AbsoluteRootData.exists_splitMaximalTorus_iff_forall_galoisAction_eq_one`: the splitting
  fields of a quasi-split group are detected by the action on the based root datum.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local II*, 4.1.2.
* A. Borel, *Automorphic L-functions*, in *Automorphic Forms, Representations, and L-functions*
  (Corvallis 1977), Part 2, §1.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-- An absolute Galois automorphism acts trivially on the based root datum exactly when it acts on
the root datum of the torus through the Weyl group. -/
theorem galoisAction_eq_one_iff {σ : Field.absoluteGaloisGroup k} :
    D.galoisAction σ = 1 ↔ D.torusGaloisAction σ ∈ D.rootDatum.weylGroup := by
  rw [D.galoisAction_eq_iff (one_mem _)]
  exact ⟨fun ⟨w, hw, h⟩ ↦ eq_inv_of_mul_eq_one_right h ▸ inv_mem hw,
    fun h ↦ ⟨_, inv_mem h, inv_mul_cancel _⟩⟩

/-- **The absolute Galois automorphisms fixing a splitting field of the group act trivially on the
based root datum.** Here the group has some split maximal torus over `K`; the torus of `D` need not
split over `K`. -/
theorem galoisAction_eq_one_of_splitMaximalTorus {K : Type u} [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)] {r : ℕ}
    (S : SplitMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H.obj) r)
    {σ : Field.absoluteGaloisGroup k} (hσ : ∀ a : K,
      σ • algebraMap K (AlgebraicClosure k) a = algebraMap K (AlgebraicClosure k) a) :
    D.galoisAction σ = 1 := by
  rw [galoisAction_eq_one_iff, ← characterMulEquiv_mem_absoluteWeylGroup_iff,
    characterMulEquiv_torusGaloisAction]
  exact HopfIdeal.toMulAut_mem_absoluteWeylGroup_of_splitMaximalTorus S
    D.isMaximalTorus_baseChange hσ

/-- **The torus of `D` splits over `K` exactly when the absolute Galois automorphisms fixing `K` act
trivially on its root datum.** -/
theorem splitTorus_baseChange_iff_forall_torusGaloisAction_eq_one (K : Type u) [Field K]
    [Algebra k K] [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)] :
    splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K)
        (FiniteTypeCommHopfAlgCat.quotient H D.torus)) ↔
      ∀ σ : Field.absoluteGaloisGroup k,
        (∀ a : K, σ • algebraMap K (AlgebraicClosure k) a = algebraMap K (AlgebraicClosure k) a) →
        D.torusGaloisAction σ = 1 := by
  rw [D.isTorus.splitTorusCommHopfAlgProperty_baseChange_iff_forall_smul_eq K]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [torusGaloisAction_eq_one_iff]
  exact Additive.ofMul.forall_congr fun _ ↦ Additive.ofMul.injective.eq_iff.symm

/-- If the torus of `D` splits over `K`, then its base change is the torus of a chosen split maximal
torus of the base change of the group to `K`. -/
theorem exists_splitMaximalTorus_of_splitTorus_baseChange {K : Type u} [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)]
    (hK : splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K)
      (FiniteTypeCommHopfAlgCat.quotient H D.torus))) :
    ∃ (r : ℕ) (S : SplitMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H.obj) r),
      S.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.torus :=
  ⟨_, HopfIdeal.exists_splitMaximalTorus_of_splitTorus (AlgebraicClosure k)
    ((splitTorusCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) D.torus).symm) hK)
    ((HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff _).mpr
      D.isMaximalTorus_baseChange)⟩

variable [CharZero k] {B : HopfIdeal k H.obj}

/-- **For a torus in a Borel subgroup over `k`, the action on the based root datum is conjugate to
the action on the root datum of the torus**, by one element of the Weyl group, independent of the
Galois automorphism. Hopf ideals reverse inclusion: `B ≤ D.torus` says that the Borel subgroup
contains the torus. -/
theorem exists_weylGroup_forall_galoisAction_eq_conj (hB : HopfIdeal.IsBorel k H.obj B)
    (hBT : B ≤ D.torus) :
    ∃ w ∈ D.rootDatum.weylGroup, ∀ σ, D.galoisAction σ = w * D.torusGaloisAction σ * w⁻¹ := by
  have := D.finite_index
  obtain ⟨ψ, hψ, hpos⟩ := hB.exists_forall_pos_smul_iff (hT := D.isTorus) D.reductive hBT
    D.isMaximalTorus_baseChange
  obtain ⟨y, hy⟩ : ∃ y : Y, ∀ x, D.rootDatum.toLinearMap x y = ψ (D.characterEquiv x) := by
    let φ : Module.Dual ℤ X := (ψ.comp D.characterEquiv.toAddEquiv.toAddMonoidHom).toIntLinearMap
    obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right D.rootDatum.toLinearMap).surjective φ
    exact ⟨y, fun x ↦ LinearMap.congr_fun hy x⟩
  have hroot (i : ι) : D.characterEquiv (D.rootDatum.root i) ∈ D.torus.absoluteRoots D.isTorus :=
    D.mem_absoluteRoots_iff.mpr ⟨i, rfl⟩
  obtain ⟨w, hw, h⟩ := D.base.exists_weylGroup_forall_conj_mem_basedAut (y := y) fun i ↦ by
    rw [RootPairing.root', hy]
    exact hψ _ (hroot i)
  refine ⟨w, hw, fun σ ↦ (D.galoisAction_eq_iff ((h _).mpr fun i ↦ ?_)).mpr ?_⟩
  · rw [RootPairing.root', RootPairing.root', hy, hy, RootPairing.Equiv.root_indexEquiv_eq_smul,
      characterEquiv_torusGaloisAction_smul]
    exact hpos σ _ (hroot i)
  · have hnormal : D.rootDatum.weylGroup.Normal := inferInstance
    exact ⟨w * (D.torusGaloisAction σ * w⁻¹ * (D.torusGaloisAction σ)⁻¹),
      mul_mem hw (hnormal.conj_mem _ (inv_mem hw) _), by group⟩

/-- For a torus in a Borel subgroup over `k`, an absolute Galois automorphism acts trivially on the
based root datum exactly when it acts trivially on the root datum of the torus. -/
theorem ker_galoisAction_eq_ker_torusGaloisAction (hB : HopfIdeal.IsBorel k H.obj B)
    (hBT : B ≤ D.torus) : D.galoisAction.ker = D.torusGaloisAction.ker := by
  obtain ⟨w, -, h⟩ := D.exists_weylGroup_forall_galoisAction_eq_conj hB hBT
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, h, conj_eq_one_iff]

/-- **Splitting fields of a quasi-split group are detected by the based root datum.** Let `T ⊆ B` be
the torus of `D` and a Borel subgroup over `k`. Then the group has a split maximal torus over `K`
exactly when the absolute Galois automorphisms fixing `K` act trivially on the based root datum. -/
theorem exists_splitMaximalTorus_iff_forall_galoisAction_eq_one
    (hB : HopfIdeal.IsBorel k H.obj B) (hBT : B ≤ D.torus) (K : Type u) [Field K]
    [Algebra k K] [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)] :
    (∃ r : ℕ, Nonempty (SplitMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H.obj) r)) ↔
      ∀ σ : Field.absoluteGaloisGroup k,
        (∀ a : K, σ • algebraMap K (AlgebraicClosure k) a = algebraMap K (AlgebraicClosure k) a) →
        D.galoisAction σ = 1 := by
  refine ⟨fun ⟨r, ⟨S⟩⟩ σ hσ ↦ D.galoisAction_eq_one_of_splitMaximalTorus S hσ, fun h ↦ ?_⟩
  obtain ⟨r, S, -⟩ := D.exists_splitMaximalTorus_of_splitTorus_baseChange <|
    (D.splitTorus_baseChange_iff_forall_torusGaloisAction_eq_one K).mpr fun σ hσ ↦
      MonoidHom.mem_ker.mp <| D.ker_galoisAction_eq_ker_torusGaloisAction hB hBT ▸
        MonoidHom.mem_ker.mpr (h σ hσ)
  exact ⟨r, ⟨S⟩⟩

end TauCeti.AbsoluteRootData
