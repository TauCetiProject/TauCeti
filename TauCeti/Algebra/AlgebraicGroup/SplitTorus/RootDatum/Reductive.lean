/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.HasRootDatum
import TauCeti.Algebra.AlgebraicGroup.Reductive.Coroot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Rational reflections in the root datum of a split reductive group

Let `T` be a split maximal torus of a reductive group `G` over a field `k` of characteristic zero,
and suppose that `T` has the root datum `P`. By definition
(`TauCeti.SplitMaximalTorus.HasRootDatum`), the reflections of `P` are induced by points of `G` over
algebraically closed extensions of `k`. This file shows that they are induced by points over `k`:
every root has a coroot over `k`, and over an algebraic closure it agrees with the coroot of `P`,
because coroots are unique. Hence the rational Weyl group of `T` is the Weyl group of `P`, and `P`
with a base is an absolute root datum of `G`.

## Main definitions

* `TauCeti.SplitMaximalTorus.HasRootDatum.absoluteRootData`: the absolute root datum of a split
  reductive group given by a root datum of a split maximal torus and a base.

## Main results

* `TauCeti.SplitMaximalTorus.HasRootDatum.isCoroot`: the coroots of `P` are the coroots of the
  roots.
* `TauCeti.SplitMaximalTorus.HasRootDatum.reflection_mem_weylGroup_of_reductive`: the reflections of
  `P` are in the rational Weyl group of `T`.
* `TauCeti.SplitMaximalTorus.HasRootDatum.isReduced_of_reductive`: `P` is reduced.
* `TauCeti.SplitMaximalTorus.HasRootDatum.weylGroup_eq_map_weylGroup_of_reductive`: the rational
  Weyl group of `T` is the Weyl group of `P`.
* `TauCeti.SplitMaximalTorus.hasRootDatum_iff_of_reductive`: `T` has the root datum `P` exactly when
  the roots of `P` are the nontrivial weights of `T` on `Lie G` and the coroots of `P` are their
  coroots.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 21.1 and Theorem 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §7.4 and §16.2.
-/

public section

open Module Multiplicative TauCeti

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {ι : Type v} {Y : Type w} [AddCommGroup Y] {r : ℕ}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {T : SplitMaximalTorus k H r}

namespace HasRootDatum

/-- **The coroots of a root datum of `T` are the coroots of the roots**: the reflection in each root
is induced by a rational point, for a reductive group over a field of characteristic zero. -/
theorem isCoroot (h : T.HasRootDatum P)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (i : ι) :
    T.IsCoroot (P.root i) (P.coroot' i) := by
  obtain ⟨β, hβ, -⟩ := T.existsUnique_isCoroot hH (α := P.root i)
    (h.nontrivialAdjointWeights_eq_range_root ▸ Set.mem_range_self i)
  -- The two functionals are coroots over the algebraic closure, so they agree.
  let K := AlgebraicClosure k
  have h' : (T.baseChange K).IsCoroot (P.root i) (P.coroot' i) :=
    (isCoroot_coroot'_iff i).mpr ((h.baseChange K).reflection_mem_weylGroup i)
  exact (hβ.baseChange K).unique h' ▸ hβ

/-- **The reflections of a split reductive group are defined over the ground field**, in
characteristic zero. Over an algebraically closed field this is `reflection_mem_weylGroup`, which
holds for every affine group of finite type. -/
theorem reflection_mem_weylGroup_of_reductive (h : T.HasRootDatum P)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (i : ι) :
    MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection P i) ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
  (isCoroot_coroot'_iff i).mp (h.isCoroot hH i)

/-- **The root datum of a split reductive group is reduced**, in characteristic zero: the
only roots proportional to a root `α` are `α` and `-α`. -/
theorem isReduced_of_reductive (h : T.HasRootDatum P)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) : P.IsReduced := by
  -- If `α` and `2α` were roots, then the bracket of a nonzero vector of weight `α` with itself
  -- would be nonzero.
  have hmem (i : ι) := Derivation.mem_nontrivialAdjointWeights.mp
    (h.nontrivialAdjointWeights_eq_range_root ▸ Set.mem_range_self i)
  have : Finite ι := h.finite_index
  refine P.isReduced_of_forall_isIndivisible fun i ↦ RootPairing.isIndivisible_iff.mpr fun j hj ↦ ?_
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hmem j).2
  have h₂ := (hmem i).2
  rw [hj, two_smul] at h₂
  exact T.lie_ne_zero_of_mem_adjointWeightSpace hH (P.ne_zero j) (P.ne_zero j) h₂ hx hx₀ hx hx₀
    (lie_self x)

/-- **The rational Weyl group of a split maximal torus is the Weyl group of its root datum**, for a
reductive group over a field of characteristic zero. -/
theorem weylGroup_eq_map_weylGroup_of_reductive (h : T.HasRootDatum P)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have : Algebra.Smooth k H := hH.smooth
  have : P.IsReduced := h.isReduced_of_reductive hH
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  exact BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ)
    h.nontrivialAdjointWeights_eq_range_root (h.reflection_mem_weylGroup_of_reductive hH)

section AbsoluteRootData

variable (h : T.HasRootDatum P)
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (b : P.Base)

/-- **The absolute root datum of a split reductive group** over a field of characteristic zero,
given by a root datum of a split maximal torus and a base. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def absoluteRootData :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k H) ι (ULift.{u} (Fin r) →₀ ℤ) Y :=
  .ofSplit hH T P b h.nontrivialAdjointWeights_eq_range_root.symm fun i _ ↦
    ⟨_, h.reflection_mem_weylGroup_of_reductive hH i, fun χ ↦ by
      rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
        ← Multiplicative.ofAdd_smul, RootPairing.Equiv.reflection_smul]⟩

/-- The torus of the absolute root datum is the given split maximal torus. -/
@[simp]
theorem torus_absoluteRootData : (h.absoluteRootData hH b).torus = T.definingIdeal :=
  AbsoluteRootData.torus_ofSplit ..

/-- The root datum of the absolute root datum is the given one. -/
@[simp]
theorem rootDatum_absoluteRootData : (h.absoluteRootData hH b).rootDatum = P :=
  AbsoluteRootData.rootDatum_ofSplit ..

/-- The base of the absolute root datum is the given one. -/
@[simp]
theorem base_absoluteRootData : (h.absoluteRootData hH b).base = b :=
  AbsoluteRootData.base_ofSplit ..

/-- The characters of the torus over the algebraic closure are identified with the character lattice
by `TauCeti.SplitMaximalTorus.characterEquiv`. -/
@[simp]
theorem characterEquiv_absoluteRootData :
    (h.absoluteRootData hH b).characterEquiv =
      T.characterEquiv (H := FiniteTypeCommHopfAlgCat.of k H) :=
  AbsoluteRootData.characterEquiv_ofSplit ..

/-- The splitting field of the absolute root datum is the ground field. -/
@[simp]
theorem splittingField_absoluteRootData : (h.absoluteRootData hH b).splittingField = ⊥ :=
  AbsoluteRootData.splittingField_ofSplit ..

/-- The absolute Galois group acts trivially on the based root datum. -/
@[simp]
theorem galoisAction_absoluteRootData : (h.absoluteRootData hH b).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The Galois action with values in the based automorphisms is trivial. -/
@[simp]
theorem basedGaloisAction_absoluteRootData : (h.absoluteRootData hH b).basedGaloisAction = 1 :=
  AbsoluteRootData.basedGaloisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData : (h.absoluteRootData hH b).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_absoluteRootData : (h.absoluteRootData hH b).splittingAction = 1 :=
  AbsoluteRootData.splittingAction_ofSplit ..

end AbsoluteRootData

end HasRootDatum

/-- **Recognition of the root datum of a split reductive group** over a field of characteristic
zero. A split maximal torus `T` has the root datum `P` if and only if the roots of `P` are the
nontrivial weights of `T` on the Lie algebra and each coroot of `P` is the coroot of its root. The
other conditions, that the root spaces are lines and that `Lie T` is the zero weight space, hold
automatically. -/
theorem hasRootDatum_iff_of_reductive
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    T.HasRootDatum P ↔
      (Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
        Set.range fun i ↦ ofAdd (P.root i)) ∧ ∀ i, T.IsCoroot (P.root i) (P.coroot' i) := by
  refine ⟨fun h ↦ ⟨h.nontrivialAdjointWeights_eq_range_root, h.isCoroot hH⟩, fun ⟨h, hc⟩ ↦
    ⟨fun x hx ↦ ?_, h.le, fun i ↦ ?_, fun K _ _ _ i ↦ ?_⟩⟩
  · obtain ⟨c, rfl⟩ := (T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hx
    exact ⟨BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) (.id k _) c, by
      rw [BialgHom.dualCotangentMap_tangentVector, BialgHom.id_comp]⟩
  · exact ⟨(LinearEquiv.ofFinrankEq _ _ ((finrank_self k).trans
      (T.finrank_adjointWeightSpace_eq_one hH (h ▸ Set.mem_range_self i)).symm))⟩
  · obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ _).mp
      ((isCoroot_coroot'_iff i).mp (hc i))
    exact ⟨_, hg.mapValue (Algebra.ofId k K)⟩

end TauCeti.SplitMaximalTorus
