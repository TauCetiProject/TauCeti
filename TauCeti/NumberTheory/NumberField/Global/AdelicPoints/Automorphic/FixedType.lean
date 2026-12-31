/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.CompactQuotient
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Automorphic forms of a fixed type on the adelic points

Let `G = Spec H` be a smooth affine group over a number field `K`. For the choices made in an
`AutomorphicData`, this file considers the automorphic forms on `G(K)\G(𝔸_K)` of a given level,
killed by a given ideal in the centre of the enveloping algebra and of a given type under `K_∞`.
Every automorphic form lies in such a space, with an open level, an ideal of finite codimension and
a finite-dimensional type.

For an open level, an ideal of finite codimension and a finite-dimensional type, the space is
finite-dimensional if `G(K_∞)` is a real reductive group with maximal compact subgroup `K_∞`, as
witnessed by a reductive Cartan datum, and if the quotient of `G(𝔸_K)` by `G(K)` and a connected
central subgroup `A` of `G(K_∞)` is compact. This is the case of a reductive group `G`
anisotropic modulo its centre, with `A` the split component of the centre at infinity.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.automorphicFormsOfType`: the space of forms.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.exists_mem_automorphicFormsOfType`: every form has a type.
* `TauCeti.AdelicPoints.AutomorphicData.finiteDimensional_automorphicFormsOfType_of_compactSpace`:
  finiteness for a compact quotient.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3 (i), p. 195.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold Pointwise TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d : AutomorphicData K H)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **The automorphic forms of a fixed type on `G(K)\G(𝔸_K)`**: those of level `J`, killed by the
ideal `𝔞` of the centre of the enveloping algebra, and of type `σ` under `K_∞`. -/
def automorphicFormsOfType (J : Subgroup (FiniteAdelicPoints (𝓞 K) K H))
    (𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)))))
    (σ : Representation ℂ d.compactSubgroupAtInfinity W) : Submodule ℂ (smoothFunctions K H) :=
  adelicSmoothFunctions.automorphicFormsOfType (infinitePointsModel K H)
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity
    d.one_le_height J 𝔞 σ

theorem automorphicFormsOfType_def {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    {σ : Representation ℂ d.compactSubgroupAtInfinity W} :
    d.automorphicFormsOfType J 𝔞 σ =
      adelicSmoothFunctions.automorphicFormsOfType (infinitePointsModel K H)
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.compactSubgroupAtInfinity
        d.one_le_height J 𝔞 σ :=
  (rfl)

variable {d} {f : smoothFunctions K H} {σ : Representation ℂ d.compactSubgroupAtInfinity W}

-- This is not a `simp` lemma, unlike its generic counterpart: instance synthesis for the enveloping
-- algebra of the infinite adelic points times out when `simp` visits the left-hand side.
theorem mem_automorphicFormsOfType {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))} :
    f ∈ d.automorphicFormsOfType J 𝔞 σ ↔ f ∈ d.automorphicForms ∧
      f.val ∈ adelicSmoothFunctions.level (infinitePointsModel K H)
        (∀ w, InfiniteLocalPoints K H w) J ∧
        (∀ z ∈ 𝔞, UniversalEnvelopingAlgebra.centralAction ℂ _ _ z f = 0) ∧
          f ∈ Representation.isotypicComponent ((adelicSmoothFunctions.rightTranslate
            (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w)
              (FiniteAdelicPoints (𝓞 K) K H)).comp
              ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) σ := by
  rw [automorphicFormsOfType_def, adelicSmoothFunctions.mem_automorphicFormsOfType,
    mem_automorphicForms]

theorem automorphicFormsOfType_le_automorphicForms
    {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))} :
    d.automorphicFormsOfType J 𝔞 σ ≤ d.automorphicForms := fun _ hf ↦
  (mem_automorphicFormsOfType.1 hf).1

/-- Shrinking the level or the ideal, or replacing the type by one of which it is a quotient,
enlarges the space of forms. -/
theorem automorphicFormsOfType_anti {J J' : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    {𝔞 𝔞' : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    {W' : Type*} [AddCommGroup W'] [Module ℂ W']
    {σ' : Representation ℂ d.compactSubgroupAtInfinity W'} (hJ : J' ≤ J) (h𝔞 : 𝔞' ≤ 𝔞)
    (π : Representation.IntertwiningMap σ' σ) (hπ : Function.Surjective π) :
    d.automorphicFormsOfType J 𝔞 σ ≤ d.automorphicFormsOfType J' 𝔞' σ' := by
  rw [automorphicFormsOfType_def, automorphicFormsOfType_def]
  exact adelicSmoothFunctions.automorphicFormsOfType_anti hJ h𝔞 π hπ

/-- Right translation by a finite adelic point `t` takes forms of level `J` to forms of level
`t J t⁻¹`, for the same ideal and the same type. -/
theorem finiteRightTranslate_mem_automorphicFormsOfType
    {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    (hf : f ∈ d.automorphicFormsOfType J 𝔞 σ) (t : FiniteAdelicPoints (𝓞 K) K H) :
    adelicSmoothFunctions.finiteRightTranslate (infinitePointsModel K H)
        (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H) t f ∈
      d.automorphicFormsOfType (MulAut.conj t • J) 𝔞 σ := by
  rw [automorphicFormsOfType_def] at hf ⊢
  exact adelicSmoothFunctions.finiteRightTranslate_mem_automorphicFormsOfType hf t
    (by simpa only [coe_groupHeight] using
      d.groupHeight.hasModerateGrowth_self_comp_mul_right (1, t))

/-- **Every automorphic form has a type**: it lies in the space of forms for some open level, some
ideal of finite codimension and some finite-dimensional representation of `K_∞`. -/
theorem exists_mem_automorphicFormsOfType (hf : f ∈ d.automorphicForms) :
    ∃ (J : OpenSubgroup (FiniteAdelicPoints (𝓞 K) K H))
      (𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
        GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))) (n : ℕ)
      (σ : Representation ℂ d.compactSubgroupAtInfinity (Fin n → ℂ)),
      Module.Finite ℂ (_ ⧸ 𝔞) ∧ f ∈ d.automorphicFormsOfType J.toSubgroup 𝔞 σ := by
  simpa only [automorphicFormsOfType_def] using
    (mem_automorphicForms.1 hf).exists_mem_automorphicFormsOfType

/-- **Finiteness of the space of automorphic forms of a fixed type, for a compact quotient.** Let
`C` be a reductive Cartan datum on `∏_w G(K_w)` with maximal compact subgroup `K_∞`, and let `A` be
a connected central subgroup of `∏_w G(K_w)`. If the quotient of the adelic points by the rational
points and `A` is compact, then the automorphic forms of an open level `J`, killed by an ideal of
finite codimension in the centre of the enveloping algebra, and of a given finite-dimensional type
under `K_∞` form a finite-dimensional space. -/
theorem finiteDimensional_automorphicFormsOfType_of_compactSpace [FiniteDimensional ℂ W]
    (C : Lie.ReductiveCartanDatum (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))
    (hC : C.fixedSubgroup = d.compactSubgroupAtInfinity)
    {A : Subgroup (∀ w, InfiniteLocalPoints K H w)} (hA : A ≤ Subgroup.center _)
    (hAc : IsPreconnected (A : Set (∀ w, InfiniteLocalPoints K H w)))
    [CompactSpace (MulAction.orbitRel.Quotient
      ↥(rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H ⊔ A.prod ⊥)
      ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H))]
    (J : OpenSubgroup (FiniteAdelicPoints (𝓞 K) K H))
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
      GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}
    (h𝔞 : Module.Finite ℂ (_ ⧸ 𝔞))
    (σ : Representation ℂ d.compactSubgroupAtInfinity W) :
    FiniteDimensional ℂ (d.automorphicFormsOfType J.toSubgroup 𝔞 σ) := by
  have : Algebra.FiniteType K H := d.integralModel.finiteType
  have (v : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [automorphicFormsOfType_def]
  exact adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType_of_compactSpace C hC hA hAc
    d.one_le_height J h𝔞 σ

end TauCeti.AdelicPoints.AutomorphicData
