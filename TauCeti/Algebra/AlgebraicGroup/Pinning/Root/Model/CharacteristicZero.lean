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
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Root groups of a pinned reductive group in characteristic zero

Let `G` be a split reductive group over a field of characteristic zero, and let `(P, b)` be a based
root datum realized on a split maximal torus `T` and a Borel subgroup of `G` by a root model
(`TauCeti.SplitMaximalTorus.RootModel`). Let `e_i` be a nonzero vector in the root space of every
simple root `α_i`. Then the `e_i` extend to vectors `X_i` in the root spaces of all roots `α_i` of
`P` with `[X_i, X_{-i}] = H_i`, where `H_i` is the coroot vector: choose any nonzero vectors at the
other positive roots, and the lowering elements of their `sl₂`-triples at the negative roots. These
vectors are the root vectors of a system of root groups `x_i : 𝔾ₐ → G`.

Applied to the root vectors of a pinning, this shows that every pinning is the one given by a system
of root groups. The parameterization of the root group of a simple root that belongs to the pinning
is then the root group `x_i` of the system.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.exists_forall_lie_eq_torusVector`: the extension of nonzero
  simple root vectors to a family of root vectors whose opposite brackets are the coroots.
* `TauCeti.SplitMaximalTorus.RootModel.exists_rootGroups_rootVector_eq`: every family of nonzero
  simple root vectors belongs to a system of root groups.
* `TauCeti.Pinning.exists_rootGroups_pinning_eq`: every pinning comes from a system of root groups.
* `TauCeti.SplitMaximalTorus.RootGroups.pinning_simpleRootHom`: the parameterizations of the simple
  root groups given by the pinning of a system of root groups are the root groups of the system.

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

omit [CharZero k] in
/-- The coroot vectors of the root datum carried to the characters of the torus are the vectors of
`Lie T` given by the coroots. -/
theorem cotangentLinearEquiv_symm_corootVector_mapDual (i : ι) :
    Derivation.cotangentLinearEquiv.symm
        (T.corootVector (P.mapDual (.refl ι) M.characterEquiv) i) =
      M.torusVector (Algebra.linearMap ℤ k ∘ₗ P.coroot' i) := by
  rw [cotangentLinearEquiv_symm_corootVector, torusVector_apply]
  congr 1
  ext x
  simp

/-- **Simple root vectors extend to all roots.** In a reductive group over a field of
characteristic zero, every family of nonzero vectors `e_i` in the simple root spaces extends to a
family of vectors `z_i` in the root spaces of all roots `α_i` such that `[z_i, z_{-i}]` is the
coroot `α_i^∨`, as a vector of `Lie T`. -/
theorem exists_forall_lie_eq_torusVector
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (e : b.support → Dual k (Bialgebra.CotangentSpace k H))
    (he : ∀ i : b.support, e i ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (.ofAdd (M.characterEquiv (P.root i))))
    (he₀ : ∀ i, e i ≠ 0) :
    ∃ z : ι → Dual k (Bialgebra.CotangentSpace k H),
      (∀ i, z i ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
        (.ofAdd (M.characterEquiv (P.root i)))) ∧
      (∀ i, ⁅z i, z (P.reflectionPerm i i)⁆ =
        M.torusVector (Algebra.linearMap ℤ k ∘ₗ P.coroot' i)) ∧
      ∀ i : b.support, z i = e i := by
  classical
  -- Extend the simple root vectors to a family of nonzero vectors in all root spaces.
  have hx (i : ι) : ∃ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (.ofAdd (M.characterEquiv (P.root i))), x ≠ 0 ∧ ∀ h : i ∈ b.support, x = e ⟨i, h⟩ := by
    by_cases h : i ∈ b.support
    · exact ⟨e ⟨i, h⟩, he ⟨i, h⟩, he₀ _, fun _ ↦ rfl⟩
    · obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (Derivation.mem_nontrivialAdjointWeights.mp (M.root_mem_nontrivialAdjointWeights i)).2
      exact ⟨x, hx, hx₀, fun h' ↦ absurd h' h⟩
  choose x hx hx₀ hxe using hx
  choose y hy t using fun i ↦ M.exists_isSl2Triple_of_mem_adjointWeightSpace hH i (hx i) (hx₀ i)
  -- Keep these vectors at the positive roots and use the lowering elements at the negative roots.
  let z (i : ι) := if b.IsPos i then x i else y (P.reflectionPerm i i)
  have hinv (i : ι) : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i :=
    TauCeti.reflectionPerm_self_involutive P i
  have hpos (i : ι) : b.IsPos (P.reflectionPerm i i) ↔ ¬b.IsPos i :=
    (isPos_reflectionPerm_self_iff_mem_negRoots P b i).trans (mem_negRoots P b i)
  refine ⟨z, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : b.IsPos i
    · simpa only [z, ite_eq_left h] using hx i
    · simpa only [z, ite_eq_right h, P.root_reflectionPerm_self, map_neg, neg_neg] using
        hy (P.reflectionPerm i i)
  · by_cases h : b.IsPos i
    · simp only [z, ite_eq_left h, ite_eq_right ((hpos i).not.mpr (not_not.mpr h)), hinv]
      exact (t i).lie_e_f
    · simp only [z, ite_eq_right h, ite_eq_left ((hpos i).mpr h)]
      rw [← lie_skew, (t _).lie_e_f, ← map_neg, P.coroot'_reflectionPerm_self, LinearMap.comp_neg,
        neg_neg]
  · simp only [z, ite_eq_left (b.isPos_of_mem_support i.property), hxe i i.property]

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

/-- **Every pinning comes from a system of root groups.** Let a root model realize the based root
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

/-- **The pinning given by root groups is parameterized by them**: the parameterization of the root
group of a simple root `α_i` that belongs to the pinning is the root group `x_i`. -/
@[simp]
theorem RootGroups.pinning_simpleRootHom [Algebra.Smooth k H] {T : SplitMaximalTorus k H r}
    {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {b : P.Base} {B : HopfIdeal k H}
    (D : T.RootGroups P)
    (hG : reductiveCommHopfAlgPropertyOver k (FiniteTypeCommHopfAlgCat.of k H))
    (hBorel : B.IsBorelOver k H) (hT : B ≤ T.definingIdeal)
    (hB : ∀ i, D.rootVector i ∈ B.lieSubalgebra ↔ b.IsPos i) (i : b.support) :
    (D.pinning hG hBorel hT).simpleRootHom (D.pinningSimpleRootEquiv hG hBorel hT hB i) =
      D.rootHom i := by
  rw [eq_comm, Pinning.eq_simpleRootHom_iff, pinning_rootVector, LinearEquiv.apply_symm_apply,
    rootVector_def]

end TauCeti.SplitMaximalTorus
