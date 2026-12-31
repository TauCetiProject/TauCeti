/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential

/-!
# Root vectors of a system of root groups

Let `x_i : 𝔾ₐ → G` be a system of root groups for a split maximal torus `T` of an affine group `G`
and a root datum `P`. The *root vector* `X_i ∈ Lie G` is the image of the unit tangent vector of
`𝔾ₐ` under the differential of `x_i`. The equivalence
`TauCeti.SplitMaximalTorus.RootGroups.rootSpaceEquiv` sends `c` to `c X_i`, so `X_i` generates the
root space of the root `α_i`. Hence this root space lies in the Lie algebra of a closed subgroup
exactly when `X_i` does.

The relation between opposite root groups gives the adjoint action of `x_{-i}` on `X_i`, in terms of
the coroot vector `H_i` (`TauCeti.SplitMaximalTorus.corootVector`) and of the root vector `X_{-i}`
of the opposite root: `Ad(x_{-i}(b)) X_i = X_i - b H_i - b² X_{-i}`. For `b = 1` this
expresses `H_i` through root vectors and one conjugate of a root vector.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootGroups.rootVector`: the root vector `X_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.coe_rootSpaceEquiv_apply`: the equivalence `rootSpaceEquiv`
  in terms of `X_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.cotangentLinearEquiv_symm_rootVector_mem`:
  the root vector `X_i` belongs to the root space of `α_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.cotangentLinearEquiv_symm_rootVector_apply_cotangentMap`:
  the value of `X_i` at a function on `G` is the linear coefficient of its restriction along `x_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_forall_coeff_one_rootHom_eq_single`: there are
  functions on `G` whose linear coefficients along the root groups are dual to the root vectors.
* `TauCeti.SplitMaximalTorus.RootGroups.forall_mem_lieSubalgebra_iff`: the root space of `α_i` lies
  in the Lie algebra of a closed subgroup exactly when `X_i` does.
* `TauCeti.SplitMaximalTorus.RootGroups.adDerivation_opposite_rootPoints_rootVector`: the adjoint
  action of the opposite root group on `X_i`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Théorème 2.1 (the relation
  between opposite root groups), and Exposé XXII, Théorème 1.1 and Notations 1.3.
-/

public section

open TauCeti.AdditiveGroup

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- **The root vector `X_i`** of a system of root groups: the image of the unit tangent vector of
`𝔾ₐ` under the differential of `x_i`. -/
noncomputable def rootVector (i : ι) : Derivation R H (Bialgebra.CounitAlgebra R H R) :=
  derivationComp (B := R) (D.rootHom i).hom (gaTangentLinearEquiv.symm 1)

/-- The root vector is the image of the unit tangent vector of `𝔾ₐ`. -/
theorem rootVector_def (i : ι) :
    D.rootVector i = derivationComp (B := R) (D.rootHom i).hom (gaTangentLinearEquiv.symm 1) :=
  (rfl)

/-- The root vector over an `R`-algebra `A` is the image of the unit tangent vector of `𝔾ₐ` over
`A`. -/
theorem mapValue_rootVector {A : Type*} [CommRing A] [Algebra R A] (i : ι) :
    Derivation.mapValue (Algebra.ofId R A) (D.rootVector i) =
      derivationComp (B := A) (D.rootHom i).hom (gaTangentLinearEquiv.symm 1) := by
  rw [rootVector_def, mapValue_derivationComp_gaTangentLinearEquiv_symm_one]

/-- **The adjoint action of the opposite root group on a root vector**:
`Ad(x_{-i}(b)) X_i = X_i - b H_i - b² X_{-i}`, over every `R`-algebra `A` and for every `b ∈ A`. -/
theorem adDerivation_opposite_rootPoints_rootVector {A : Type*} [CommRing A] [Algebra R A] (i : ι)
    (b : A) :
    Derivation.adDerivation A ((Bialgebra.CounitAlgebra.pointsMulEquiv R H A).symm
        (D.rootPoints (P.reflectionPerm i i) (.ofAdd b)))
        (Derivation.mapValue (Algebra.ofId R A) (D.rootVector i)) =
      Derivation.mapValue (Algebra.ofId R A) (D.rootVector i) -
        b • Derivation.mapValue (Algebra.ofId R A) (T.corootVector P i) -
        b ^ 2 • Derivation.mapValue (Algebra.ofId R A) (D.rootVector (P.reflectionPerm i i)) := by
  -- Over the dual numbers `x_i(ε) = 1 + ε X_i`, and `1 + ε b` is a unit.
  have h := D.opposite_mul_rootPoints i (.inr 1 : DualNumber A) (.inl b) (dualNumberUnit b)
    (by ext <;> simp)
  have ha : (↑(dualNumberUnit b)⁻¹ * .inr 1 : DualNumber A) = .inr 1 := by
    ext <;> simp
  have hb : (↑(dualNumberUnit b)⁻¹ * .inl b : DualNumber A) = .inr (-b ^ 2) + .inl b := by
    ext <;> simp [sq]
  have hg : D.rootPoints (P.reflectionPerm i i) (.ofAdd (.inl b)) =
      AlgHom.mapValue (TrivSqZeroExt.inlAlgHom R A A)
        (D.rootPoints (P.reflectionPerm i i) (.ofAdd b)) := by
    rw [mapValue_rootPoints, TrivSqZeroExt.inlAlgHom_apply]
  rw [ha, hb, ofAdd_add, map_mul, rootPoints_inr, rootPoints_inr, ← map_inv, dualNumberUnit_inv,
    T.corootPoints_dualNumberUnit, hg, one_smul, ← mapValue_rootVector, ← mapValue_rootVector,
    WithConv.mapValue_inlAlgHom_mul_dualNumberPoint] at h
  refine Derivation.dualNumberPoint_injective ?_
  rw [← mul_assoc, mul_left_inj, ← Derivation.dualNumberPoint_add,
    ← Derivation.dualNumberPoint_add] at h
  rw [h, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- If the root group `x_i` has values in the closed subgroup `B`, then `X_i ∈ Lie B`. -/
theorem rootVector_mem_lieSubalgebra_of_forall_eq_zero {B : HopfIdeal R H} {i : ι}
    (h : ∀ x ∈ B, (D.rootHom i).hom x = 0) : D.rootVector i ∈ B.lieSubalgebra :=
  HopfIdeal.derivationComp_mem_lieSubalgebra_of_forall_eq_zero h _

/-- The linear coefficient of a function at `x_i` is the value of the root vector `X_i` at it. -/
@[simp]
theorem cotangentLinearEquiv_symm_rootVector_apply_cotangentMap (i : ι) (a : H) :
    Derivation.cotangentLinearEquiv.symm (D.rootVector i) (Bialgebra.cotangentMap R H a) =
      coeff R 1 ((D.rootHom i).hom a) := by
  rw [← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    rootVector_def, algEquivSelf_derivationComp_apply, algEquivSelf_gaTangentLinearEquiv_symm_apply,
    smul_eq_mul, mul_one, BialgHom.coe_toAlgHom]

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The trivialization `rootSpaceEquiv` of the root space of `α_i` sends `c` to `c X_i`. The
attribute is `simp↓` so that `simp` applies it before it rewrites the type of the left side. -/
@[simp↓]
theorem coe_rootSpaceEquiv_apply (i : ι) (c : R) :
    (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      c • Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  have h (c : R) : c • D.rootSpaceEquiv i 1 = D.rootSpaceEquiv i c := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [← h, Submodule.coe_smul, coe_rootSpaceEquiv_apply_eq_dualCotangentMap, rootVector_def,
    Derivation.dualCotangentMap_cotangentLinearEquiv_symm]

/-- The root vector `X_i` belongs to the root space of `α_i`. The attribute is `simp↓` as for
`coe_rootSpaceEquiv_apply`. -/
@[simp↓]
theorem cotangentLinearEquiv_symm_rootVector_mem (i : ι) :
    Derivation.cotangentLinearEquiv.symm (D.rootVector i) ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)) := by
  have h := (D.rootSpaceEquiv i 1).property
  rwa [coe_rootSpaceEquiv_apply, one_smul] at h

/-- **Functions dual to the root vectors.** For every `i` there is a function on `G` at which the
root vector `X_i` takes the value `1` and every other root vector takes the value `0`. -/
theorem exists_forall_coeff_one_rootHom_eq_single [DecidableEq ι] (i : ι) :
    ∃ h : H, ∀ j, coeff R 1 ((D.rootHom j).hom h) = (Pi.single i 1 : ι → R) j := by
  -- The coordinate of a tangent vector in the root space of `α_i` is a functional on the tangent
  -- space. It is the evaluation at an element of the cotangent space, which is reflexive.
  let hc := T.coordinateMap.hom.isCompl_adjointWeightSpace (.ofAdd (P.root i))
  let p : Module.Dual R (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    (D.rootSpaceEquiv i).symm.toLinearMap ∘ₗ Submodule.projectionOnto _ _ hc
  obtain ⟨h, hh⟩ := Bialgebra.cotangentMap_surjective R H
    ((Module.evalEquiv R (Bialgebra.CotangentSpace R H)).symm p)
  refine ⟨h, fun j ↦ ?_⟩
  rw [← D.cotangentLinearEquiv_symm_rootVector_apply_cotangentMap, hh,
    Module.apply_evalEquiv_symm_apply]
  obtain rfl | hij := eq_or_ne j i
  · have h₁ := D.coe_rootSpaceEquiv_apply j 1
    rw [one_smul] at h₁
    simp only [p, LinearMap.comp_apply, ← h₁, Submodule.projectionOnto_apply_left]
    simp
  · have hj := (Submodule.projectionOnto_apply_eq_zero_iff hc).mpr <|
      Submodule.mem_iSup_of_mem _ <| Submodule.mem_iSup_of_mem
        (fun h ↦ hij (P.root.injective (Multiplicative.ofAdd.injective h)))
        (D.cotangentLinearEquiv_symm_rootVector_mem j)
    simp only [p, LinearMap.comp_apply, hj]
    simp [hij]

/-- **The root space of `α_i` lies in `Lie B` exactly when `X_i` does.** -/
theorem forall_mem_lieSubalgebra_iff (B : HopfIdeal R H) (i : ι) :
    (∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)),
      Derivation.cotangentLinearEquiv (B := R) x ∈ B.lieSubalgebra) ↔
      D.rootVector i ∈ B.lieSubalgebra := by
  constructor
  · intro h
    simpa only [LinearEquiv.apply_symm_apply] using
      h _ (D.cotangentLinearEquiv_symm_rootVector_mem i)
  · intro h x hx
    obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨x, hx⟩
    have hx' : x = c • Derivation.cotangentLinearEquiv.symm (D.rootVector i) :=
      (congrArg Subtype.val hc).symm.trans (D.coe_rootSpaceEquiv_apply i c)
    rw [hx', map_smul, LinearEquiv.apply_symm_apply]
    exact B.lieSubalgebra.smul_mem c h

end TauCeti.SplitMaximalTorus.RootGroups
