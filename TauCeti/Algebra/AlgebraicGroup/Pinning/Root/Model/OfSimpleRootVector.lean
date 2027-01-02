/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence

/-!
# The pinning given by a root model and simple root vectors

Let `G` be a reductive group over a field of characteristic zero, with a split maximal torus `T` and
a Borel subgroup `B` containing `T`. A root model of `(G, B, T)` over a based root datum and a
nonzero vector in each simple root space give a pinning of `G`, and the root model is one of the
pinned group. This is `TauCeti.SplitMaximalTorus.pinningOfRootVector` with the simple roots indexed
by the members of the base.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.pinningOfSimpleRootVector`: the pinning given by a root model
  and vectors in the simple root spaces.
* `TauCeti.SplitMaximalTorus.RootModel.pinningOfSimpleRootVectorRootModel`: the root model on that
  pinning.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.pinningOfSimpleRootVectorRootModel_simpleRootVector`: the
  simple root vectors of the pinning are the given vectors.

## References

* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, §§5.1 and 6.1.
-/

public section

noncomputable section

open RootPairing

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.Smooth k H] {r : ℕ}
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {P : RootDatum ι X Y} {b : P.Base}
  (M : T.RootModel B b)

private theorem exists_eq_root {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsSimpleRoot B α) :
    ∃ i : b.support, M.characterEquiv (P.root i) = α :=
  let ⟨i, hi, h⟩ := (M.isSimpleRoot_iff α).mp hα
  ⟨⟨i, hi⟩, h⟩

private theorem injective_characterEquiv_root :
    Function.Injective fun i : b.support ↦ M.characterEquiv (P.root i) :=
  M.characterEquiv.injective.comp (P.root.injective.comp Subtype.val_injective)

variable [CharZero k]
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (hB : B.IsBorelOver k H)
  (hBT : B ≤ T.definingIdeal) (x : b.support → Module.Dual k (Bialgebra.CotangentSpace k H))
  (hx : ∀ i : b.support, x i ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
    (Multiplicative.ofAdd (M.characterEquiv (P.root i))))
  (hx₀ : ∀ i, x i ≠ 0)

/-- **The pinning given by a root model and simple root vectors.** The torus and the Borel subgroup
are those of the root model, and the vector of the simple root `i` is `x i`, a nonzero element of
the root space of `i`. -/
def pinningOfSimpleRootVector : Pinning k H r :=
  T.pinningOfRootVector hH hB hBT
    (Function.extend (fun i : b.support ↦ M.characterEquiv (P.root i)) x 0)
    (fun _ hα ↦ by
      obtain ⟨i, rfl⟩ := M.exists_eq_root hα
      rw [M.injective_characterEquiv_root.extend_apply]
      exact hx i)
    fun _ hα ↦ by
      obtain ⟨i, rfl⟩ := M.exists_eq_root hα
      rw [M.injective_characterEquiv_root.extend_apply]
      exact hx₀ i

/-- The torus of the pinning is the torus of the root model. -/
@[simp]
theorem pinningOfSimpleRootVector_torus :
    (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).torus = T :=
  T.pinningOfRootVector_torus ..

/-- The Borel subgroup of the pinning is that of the root model. -/
@[simp]
theorem pinningOfSimpleRootVector_borel :
    (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).borel = B :=
  T.pinningOfRootVector_borel ..

/-- The root vectors of the pinning, in terms of the extension of `x` by zero to all characters. -/
private theorem pinningOfSimpleRootVector_rootVector
    (α : {α // (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).torus.IsSimpleRoot
      (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).borel α}) :
    (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).rootVector α =
      Function.extend (fun i : b.support ↦ M.characterEquiv (P.root i)) x 0 α :=
  -- By definition the pinning is `pinningOfRootVector` of this extension. It cannot be rewritten,
  -- because the type of `α` depends on it.
  T.pinningOfRootVector_rootVector ..

/-- A root model, as a root model of the pinning given by simple root vectors. -/
def pinningOfSimpleRootVectorRootModel :
    (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).torus.RootModel
      (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).borel b :=
  M.copy (M.pinningOfSimpleRootVector_torus hH hB hBT x hx hx₀)
    (M.pinningOfSimpleRootVector_borel hH hB hBT x hx hx₀)

/-- The character isomorphism is unchanged. -/
@[simp]
theorem pinningOfSimpleRootVectorRootModel_characterEquiv :
    (M.pinningOfSimpleRootVectorRootModel hH hB hBT x hx hx₀).characterEquiv = M.characterEquiv :=
  M.copy_characterEquiv ..

/-- **The simple root vectors of the pinning are the given ones.** -/
@[simp]
theorem pinningOfSimpleRootVectorRootModel_simpleRootVector (i : b.support) :
    (M.pinningOfSimpleRootVectorRootModel hH hB hBT x hx hx₀).simpleRootVector i = x i := by
  rw [simpleRootVector_eq_rootVector, pinningOfSimpleRootVector_rootVector]
  simp only [pinningOfSimpleRootVectorRootModel_characterEquiv]
  exact M.injective_characterEquiv_root.extend_apply _ _ _

end TauCeti.SplitMaximalTorus.RootModel
