/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.Clutching
public import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.UniversalProperty

/-!
# The split node as a clutching of two affine lines

Over any commutative base ring, the coordinate ring of the split node is the fibre product of
the two polynomial rings over evaluation at zero. The scheme of the split node is therefore
the pushout of two affine lines along their origins, in the category of all schemes.

## References

* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II*, Section 3.
* [GromovWitten, standard node](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/StandardNode.lean).
-/

public section

noncomputable section

open Polynomial CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.NodeAlgebra

universe u
variable (R : Type u) [CommRing R]

/-- The split node is the geometric pushout of its two affine-line branches along their
origins, with the two incoming morphisms induced by restriction to the branches. -/
theorem isGeometricPushout_SpecMap_branchMap :
    TauCeti.AlgebraicGeometry.IsGeometricPushout
      (Spec.map (CommRingCat.ofHom (aeval (0 : R) : R[X] →ₐ[R] R).toRingHom))
      (Spec.map (CommRingCat.ofHom (aeval (0 : R) : R[X] →ₐ[R] R).toRingHom))
      (Spec.map (CommRingCat.ofHom ((AlgHom.fst R R[X] R[X]).comp (branchMap R)).toRingHom))
      (Spec.map (CommRingCat.ofHom ((AlgHom.snd R R[X] R[X]).comp (branchMap R)).toRingHom)) := by
  let f : R[X] →ₐ[R] R := aeval (0 : R)
  let p := f.toRingHom
  let e : NodeAlgebra R 0 ≃+* p.pullback p :=
    (branchPullbackEquiv R).toRingEquiv.trans (f.pullbackRingEquiv f).symm
  have hp : Function.Surjective p := fun r ↦ ⟨C r, by simp [p, f]⟩
  have he (z : NodeAlgebra R 0) : (e z : R[X] × R[X]) = branchMap R z := by
    exact (AlgHom.coe_pullbackRingEquiv_symm_apply f f _).trans
      (coe_branchPullbackEquiv_apply R z)
  have hf : (p.pullbackFst p).comp e.toRingHom =
      ((AlgHom.fst R R[X] R[X]).comp (branchMap R)).toRingHom := by
    apply RingHom.ext
    intro z
    exact congrArg Prod.fst (he z)
  have hg : (p.pullbackSnd p).comp e.toRingHom =
      ((AlgHom.snd R R[X] R[X]).comp (branchMap R)).toRingHom := by
    apply RingHom.ext
    intro z
    exact congrArg Prod.snd (he z)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := inferInstanceAs
    (IsIso e.toCommRingCatIso.hom)
  have h := (p.isGeometricPushout_SpecMap_pullback p hp).comp_isIso
    (Spec.map (CommRingCat.ofHom e.toRingHom))
  simpa only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hf, hg] using h

/-- The scheme of the split node is the pushout of its two affine-line branches along their
origins. -/
theorem isPushout_SpecMap_branchMap :
    IsPushout (Spec.map (CommRingCat.ofHom (aeval (0 : R) : R[X] →ₐ[R] R).toRingHom))
      (Spec.map (CommRingCat.ofHom (aeval (0 : R) : R[X] →ₐ[R] R).toRingHom))
      (Spec.map (CommRingCat.ofHom ((AlgHom.fst R R[X] R[X]).comp (branchMap R)).toRingHom))
      (Spec.map (CommRingCat.ofHom ((AlgHom.snd R R[X] R[X]).comp (branchMap R)).toRingHom)) :=
  (isGeometricPushout_SpecMap_branchMap R).isPushout

end TauCeti.NodeAlgebra
