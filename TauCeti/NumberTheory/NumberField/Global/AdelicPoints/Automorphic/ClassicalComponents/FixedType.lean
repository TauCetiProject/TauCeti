/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.ClassicalComponents.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.FixedType
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.FixedType
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Classical components of automorphic forms of a fixed type on adelic points

Let `G = Spec H` be a smooth affine group over a number field `K` and let `U` be an open subgroup
of `G(𝔸_{K,f})`. Representatives `t i` of the class set `G(K)\G(𝔸_{K,f})/U` have the arithmetic
groups `Γ_i = G(K) ∩ t i U (t i)⁻¹`. This file shows that the automorphic forms on `G(K)\G(𝔸_K)` of
level `U`, killed by an ideal `𝔞` of the centre of the enveloping algebra and of type `σ` under
`K_∞`, are the families of classical automorphic forms for the groups `Γ_i` with the same ideal and
the same type. So the first space is finite-dimensional exactly when all the classical ones are.
Neither finiteness statement is proved here.

As for all automorphic forms, the comparison needs a finite class set and polynomial reduction
(`TauCeti.HasPolynomialReduction`). For `GL_n` both hold at every open level.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.classicalAutomorphicFormsOfTypeEquiv`: the equivalence.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicFormsOfType_iff_forall_slice`: a function of
  level `U` is an automorphic form with ideal `𝔞` and type `σ` exactly when its components are
  classical automorphic forms with ideal `𝔞` and type `σ`. It assumes polynomial reduction for one
  compact level with finitely many representatives.
* `TauCeti.AdelicPoints.AutomorphicData.finiteDimensional_automorphicFormsOfType`: finiteness for
  the arithmetic groups implies finiteness for `G(K)\G(𝔸_K)`, if the class set is finite.
* `TauCeti.AdelicPoints.AutomorphicData.finiteDimensional_automorphicFormsOfType_iff`: the two are
  equivalent, if polynomial reduction holds.
* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicFormsOfType_generalLinear_iff` and
  `TauCeti.AdelicPoints.AutomorphicData.finiteDimensional_automorphicFormsOfType_generalLinear_iff`:
  the same for `GL_n`, where polynomial reduction is a theorem.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3 (i)–(ii), p. 195.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

section Smooth

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d : AutomorphicData K H) {ι : Type*} [Finite ι]
  {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)} {t : ι → FiniteAdelicPoints (𝓞 K) K H}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ d.compactSubgroupAtInfinity W}

/-- The space of forms in terms of the bundled height `d.groupHeight`, for which the comparison is
stated. -/
private theorem automorphicFormsOfType_eq_groupHeight
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))} :
    d.automorphicFormsOfType U 𝔞 σ =
      adelicSmoothFunctions.automorphicFormsOfType (infinitePointsModel K H)
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity
        d.groupHeight.one_le U 𝔞 σ := by
  simp only [automorphicFormsOfType_def, coe_groupHeight]

/-- **Automorphic forms of a fixed type are the functions with classical automorphic components of
that type.** Let `U` be any subgroup of `G(𝔸_{K,f})`, not necessarily open, and let the family `s`
meet every class of `U`. Assume polynomial reduction for one compact level `J` and finitely many
representatives `t`. Then a smooth function on `G(K)\G(𝔸_K)` that is right invariant under `U` is an
automorphic form with ideal `𝔞` and type `σ` exactly when its component at each `s k` is a classical
automorphic form with ideal `𝔞` and type `σ` for the arithmetic group of `s k`. -/
theorem mem_automorphicFormsOfType_iff_forall_slice
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    (hJ : IsCompact (J : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hJt : HasPolynomialReduction d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J t)
    {κ : Type*} {s : κ → FiniteAdelicPoints (𝓞 K) K H}
    (hs : ∀ x, ∃ k, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H, ∃ u ∈ U,
      γ.2 * s k * u = x) {f : smoothFunctions K H}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel (infinitePointsModel K H)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U) :
    f ∈ d.automorphicFormsOfType U 𝔞 σ ↔ ∀ k,
      adelicSmoothFunctions.slice _ _ (s k) f ∈
        classicalAutomorphicFormsOfType (infinitePointsModel K H)
          (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (s k))
          d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le 𝔞 σ := by
  rw [automorphicFormsOfType_eq_groupHeight]
  exact adelicSmoothFunctions.mem_automorphicFormsOfType_iff_forall_slice_of_isCompact hJt hJ hs hf

variable (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
  (ht : IsComponentSystem (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U t)
  (hd : HasPolynomialReduction d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U t)

variable (σ) in
/-- **Automorphic forms of a fixed type are families of classical automorphic forms of that type.**
Under the hypotheses of `TauCeti.AdelicPoints.AutomorphicData.classicalAutomorphicEquiv`, the map
`f ↦ (x ↦ f (x, t i))_i` identifies the automorphic forms of level `U`, ideal `𝔞` and type `σ` with
the families of classical automorphic forms of ideal `𝔞` and type `σ` for the arithmetic groups of
the `t i`. -/
def classicalAutomorphicFormsOfTypeEquiv
    (𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))) :
    d.automorphicFormsOfType U 𝔞 σ ≃ₗ[ℂ]
      ((i : ι) → classicalAutomorphicFormsOfType (infinitePointsModel K H)
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le 𝔞 σ) :=
  (LinearEquiv.ofEq _ _ d.automorphicFormsOfType_eq_groupHeight).trans
    (adelicSmoothFunctions.classicalAutomorphicFormsOfTypeEquiv d.compactSubgroupAtInfinity σ hU
      ⟨1, fun x u _ ↦ by simpa using d.height_mk_one_le x u⟩ ht hd 𝔞)

@[simp]
theorem coe_classicalAutomorphicFormsOfTypeEquiv_apply
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    (f : d.automorphicFormsOfType U 𝔞 σ) (i : ι) :
    (d.classicalAutomorphicFormsOfTypeEquiv σ hU ht hd 𝔞 f i).val =
      adelicSmoothFunctions.slice _ _ (t i) f := by
  rw [classicalAutomorphicFormsOfTypeEquiv, LinearEquiv.trans_apply,
    adelicSmoothFunctions.coe_classicalAutomorphicFormsOfTypeEquiv_apply,
    LinearEquiv.coe_ofEq_apply]

/-- The components of the form glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalAutomorphicFormsOfTypeEquiv_symm
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    (m : (i : ι) → classicalAutomorphicFormsOfType (infinitePointsModel K H)
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
      d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le 𝔞 σ) (i : ι) :
    adelicSmoothFunctions.slice _ _ (t i)
        ((d.classicalAutomorphicFormsOfTypeEquiv σ hU ht hd 𝔞).symm m).val = (m i).val := by
  rw [← d.coe_classicalAutomorphicFormsOfTypeEquiv_apply hU ht hd, LinearEquiv.apply_symm_apply]

/-- **Finiteness for arithmetic groups implies finiteness for the adelic group.** If the finite
family `t` meets every class of `G(K)\G(𝔸_{K,f})/U` and, for each `t i`, the classical automorphic
forms of ideal `𝔞` and type `σ` for its arithmetic group make up a finite-dimensional space, then so
do the automorphic forms on `G(K)\G(𝔸_K)` of level `U`, ideal `𝔞` and type `σ`. Polynomial reduction
is not needed. -/
theorem finiteDimensional_automorphicFormsOfType
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    (ht : ∀ x, ∃ i, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H, ∃ u ∈ U,
      γ.2 * t i * u = x)
    [∀ i, FiniteDimensional ℂ (classicalAutomorphicFormsOfType (infinitePointsModel K H)
      (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
      d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le 𝔞 σ)] :
    FiniteDimensional ℂ (d.automorphicFormsOfType U 𝔞 σ) := by
  rw [automorphicFormsOfType_eq_groupHeight]
  exact adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType ht

include hU hd in
/-- **Finiteness for the adelic space is finiteness for all the classical spaces.** Assume
polynomial reduction at the open level `U` with the finite family `t`. The automorphic forms on
`G(K)\G(𝔸_K)` of level `U`, ideal `𝔞` and type `σ` make up a finite-dimensional space exactly when,
for each `t i`, the classical automorphic forms of ideal `𝔞` and type `σ` for its arithmetic group
do. -/
theorem finiteDimensional_automorphicFormsOfType_iff
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))} :
    FiniteDimensional ℂ (d.automorphicFormsOfType U 𝔞 σ) ↔
      ∀ i, FiniteDimensional ℂ (classicalAutomorphicFormsOfType (infinitePointsModel K H)
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) U (t i))
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le 𝔞 σ) := by
  rw [automorphicFormsOfType_eq_groupHeight]
  exact adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType_iff hU
    ⟨1, fun x u _ ↦ by simpa using d.height_mk_one_le x u⟩ hd

end Smooth

/-! ### The general linear group -/

section GeneralLinear

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
  (d : AutomorphicData K (GeneralLinear.coordinateHopfAlgebra K n)) {ι : Type*}
  {U : Subgroup (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))}
  {t : ι → FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)}
  (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))))
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ d.compactSubgroupAtInfinity W}

/-- **Classical and adelic automorphic forms of a fixed type on `GL_n`.** Let `U` be any subgroup of
`GL_n(𝔸_{K,f})` and let the family `t` meet every class of `GL_n(K)\GL_n(𝔸_{K,f})/U`. A smooth
function on `GL_n(K)\GL_n(𝔸_K)` that is right invariant under `U` is an automorphic form with ideal
`𝔞` and type `σ` exactly when its component at each `t i` is a classical automorphic form with ideal
`𝔞` and type `σ` for the arithmetic group of `t i`. -/
theorem mem_automorphicFormsOfType_generalLinear_iff
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (∀ w, InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w))))}
    (ht : ∀ x, ∃ i, ∃ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
      (GeneralLinear.coordinateHopfAlgebra K n), ∃ u ∈ U, γ.2 * t i * u = x)
    {f : smoothFunctions K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hf : f ∈ adelicSmoothFunctions.leftInvariantLevel
      (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
        (GeneralLinear.coordinateHopfAlgebra K n)) U) :
    f ∈ d.automorphicFormsOfType U 𝔞 σ ↔ ∀ i,
      adelicSmoothFunctions.slice _ _ (t i) f ∈
        classicalAutomorphicFormsOfType
          (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
          (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
            (GeneralLinear.coordinateHopfAlgebra K n)) U (t i))
          d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le 𝔞 σ := by
  obtain ⟨V⟩ := (inferInstance : Nonempty (CompactOpenSubgroup
    (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))))
  let J : Subgroup (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)) :=
    V.toSubgroup
  have := finite_classSet_generalLinear (U := J) V.isOpen
  exact d.mem_automorphicFormsOfType_iff_forall_slice (ι := ClassSet J) V.isCompact
    (d.hasPolynomialReduction_generalLinear V.isOpen
      (isComponentSystem_classSet_out J).exists_mul_mul_eq) ht hf

include hU in
/-- **Finiteness for `GL_n` is finiteness for its arithmetic groups.** The automorphic forms on
`GL_n(K)\GL_n(𝔸_K)` of open level `U`, ideal `𝔞` and type `σ` make up a finite-dimensional space
exactly when, for every class of `GL_n(K)\GL_n(𝔸_{K,f})/U`, the classical automorphic forms of ideal
`𝔞` and type `σ` for its arithmetic group do. -/
theorem finiteDimensional_automorphicFormsOfType_generalLinear_iff
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (∀ w, InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w))))} :
    FiniteDimensional ℂ (d.automorphicFormsOfType U 𝔞 σ) ↔
      ∀ c : ClassSet U, FiniteDimensional ℂ (classicalAutomorphicFormsOfType
        (infinitePointsModel K (GeneralLinear.coordinateHopfAlgebra K n))
        (componentSubgroup (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K
          (GeneralLinear.coordinateHopfAlgebra K n)) U c.out)
        d.compactSubgroupAtInfinity d.groupHeight.restrictFst.one_le 𝔞 σ) :=
  have := finite_classSet_generalLinear hU
  d.finiteDimensional_automorphicFormsOfType_iff (ι := ClassSet U) hU
    (d.hasPolynomialReduction_generalLinear hU (isComponentSystem_classSet_out U).exists_mul_mul_eq)

end GeneralLinear

end TauCeti.AdelicPoints.AutomorphicData
