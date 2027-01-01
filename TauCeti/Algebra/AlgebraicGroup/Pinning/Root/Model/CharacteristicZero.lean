/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Parameterization
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.CharacteristicZero
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Root groups of a pinned reductive group in characteristic zero

Let `G` be a split reductive group over a field of characteristic zero, and let `(P, b)` be a based
root datum realized on a split maximal torus `T` and a Borel subgroup of `G` by a root model
(`TauCeti.SplitMaximalTorus.RootModel`). Let `e_i` be a nonzero vector in the root space of every
simple root `α_i`. Then the `e_i` extend to root vectors `X_i` of all roots, with `[X_i, X_{-i}]` the
coroot vector (`TauCeti.SplitMaximalTorus.RootModel.exists_forall_lie_eq_torusVector`), and these
are the root vectors of a system of root groups `x_i : 𝔾ₐ → G`.

Applied to the root vectors of a pinning whose torus and Borel subgroup realize `(P, b)`, this shows
that the pinning is the one given by a system of root groups. The parameterization of the root group
of a simple root that belongs to the pinning is then the root group `x_i` of the system
(`TauCeti.SplitMaximalTorus.RootGroups.pinning_simpleRootHom`).

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.exists_rootGroups_rootVector_eq`: every family of nonzero
  simple root vectors belongs to a system of root groups.
* `TauCeti.Pinning.exists_rootGroups_pinning_eq`: a pinning whose torus and Borel subgroup realize a
  based root datum comes from a system of root groups.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1, and
  Exposé XXIII, §1.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 21 and 23.
-/

public section

open CategoryTheory Module TauCeti.AdditiveGroup

namespace TauCeti.SplitMaximalTorus

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ} {P : RootDatum ι X Y} {b : P.Base}

namespace RootModel

variable {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (M : T.RootModel B b)

/-- **Root groups with given simple root vectors.** In a reductive group over a field of
characteristic zero, every family of nonzero vectors in the simple root spaces consists of the
simple root vectors of a system of root groups, for the root datum carried to the characters of the
torus by the root model. -/
theorem exists_rootGroups_rootVector_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (e : b.support → Dual k (Bialgebra.CotangentSpace k H))
    (he : ∀ i : b.support, e i ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (.ofAdd (M.characterEquiv (P.root i))))
    (he₀ : ∀ i, e i ≠ 0) :
    ∃ D : T.RootGroups (P.mapDual (.refl ι) M.characterEquiv), ∀ i : b.support,
      D.rootVector i = Derivation.cotangentLinearEquiv (e i) := by
  obtain ⟨z, hz, hlie, hze⟩ := M.exists_forall_lie_eq_torusVector hH e he he₀
  have hperm (i : ι) : P.reflectionPerm i i =
      (P.mapDual (.refl ι) M.characterEquiv).reflectionPerm i i := by
    simpa using (P.equivMapDual (.refl ι) M.characterEquiv).toHom.indexEquiv_reflectionPerm i i
  obtain ⟨D, hD, -⟩ := (RootGroups.existsUnique_rootVector_eq_iff_of_reductive
    (P := P.mapDual (.refl ι) M.characterEquiv)
    (X := fun i ↦ Derivation.cotangentLinearEquiv (z i)) hH fun χ hχ ↦ by
      obtain ⟨i, hi⟩ := (M.mem_nontrivialAdjointWeights_iff χ).mp hχ
      exact ⟨i, (congrArg Multiplicative.ofAdd (P.mapDual_root_apply (.refl ι)
        M.characterEquiv i)).trans hi⟩).mpr
    ⟨fun i ↦ by simpa using hz i, fun i ↦ by
      rw [← hperm, ← Derivation.cotangentLinearEquiv_bracket, ← LinearEquiv.eq_symm_apply,
        cotangentLinearEquiv_symm_corootVector_mapDual, hlie]⟩
  exact ⟨D, fun i ↦ (congrFun hD i).trans (congrArg _ (hze i))⟩

end RootModel

/-- **Pinnings come from systems of root groups.** Let a root model realize the based root
datum `(P, b)` on the torus and the Borel subgroup of a pinning of a reductive group over a field of
characteristic zero. Then the pinning is the one given by a system of root groups for `P`, carried
to the characters of the torus by the root model. -/
theorem _root_.TauCeti.Pinning.exists_rootGroups_pinning_eq [Algebra.Smooth k H] (p : Pinning k H r)
    (M : p.torus.RootModel p.borel b) :
    ∃ D : p.torus.RootGroups (P.mapDual (.refl ι) M.characterEquiv),
      D.pinning p.reductive p.isBorel p.borel_le_torus = p := by
  have hs (i : b.support) : p.torus.IsSimpleRoot p.borel (M.characterEquiv (P.root i)) :=
    (M.isSimpleRoot_root_iff i).mpr i.property
  obtain ⟨D, hD⟩ := M.exists_rootGroups_rootVector_eq p.reductive.reductiveCommHopfAlgProperty
    (fun i ↦ p.rootVector ⟨_, hs i⟩) (fun i ↦ p.rootVector_mem ⟨_, hs i⟩)
    fun i ↦ p.rootVector_ne_zero ⟨_, hs i⟩
  refine ⟨D, Pinning.ext_rootVector (D.pinning_torus ..) (D.pinning_borel ..) fun α hα hα' ↦ ?_⟩
  obtain ⟨i, rfl⟩ := D.exists_root_eq_of_isSimpleRoot hα'
  have hi : i ∈ b.support := (M.isSimpleRoot_root_iff i).mp (by simpa using hα')
  rw [Pinning.rootVector_def, D.coe_pinning_rootSpaceEquiv_apply, D.coe_rootSpaceEquiv_apply,
    one_smul, hD ⟨i, hi⟩, LinearEquiv.symm_apply_apply]
  exact congrArg p.rootVector (Subtype.ext (P.mapDual_root_apply (.refl ι) M.characterEquiv i).symm)

end TauCeti.SplitMaximalTorus
