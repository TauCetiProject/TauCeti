/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
public import TauCeti.AlgebraicGeometry.GroupScheme.TranslationStabilizer
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ContractedCurve
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Finite translation stabilizers on abelian varieties

Let `A` be an abelian variety over an algebraically closed field `K` and `Z` a closed subset of
`A`, for instance the support of an effective divisor. This file proves the first step of the
effective divisor criterion for ampleness: if `Z` contains no translate of a positive-dimensional
abelian subvariety, then the group of rational points `x` with `x + Z = Z` is finite.

If the stabilizer `H` is infinite, the identity component `B` of its reduced Zariski closure has
positive dimension (`finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero`).
Indeed, if `B` is a point, then the connected component of the identity in the closure is a
point, and so is the connected component of every rational point of `H`, its translate; distinct
points of `H` then lie in distinct connected components of the closure, of which there are only
finitely many. On the other hand, for a rational point `x` of `Z`, the condition `h * x ∈ Z` on
`h` is closed and holds on `H`, so it holds on the closure of `H` and in particular on `B`:
the translate `B + x` lies in `Z`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_range_subset_of_infinite_translationStabilizer`).

The stabilizer is then kept as a scheme: for a closed subscheme `D`, for instance an effective
divisor, the closed transporter of `D` into itself, with its nilpotent structure, has only
finitely many closed points, all of them rational points of the stabilizer of the support, so it
is finite over `K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_transporterIdeal_subschemeι`). The remaining
steps of the criterion, that the kernel of the Mumford map of `O(D)` lies in this stabilizer and
that the resulting nondegenerate effective line bundle is ample, need the theorem of the square
and Riemann–Roch and are not treated here.

## Main results

* `finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero`: a group of rational points
  whose closure has zero-dimensional identity component is finite.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_range_subset_of_infinite_translationStabilizer`:
  a closed set with infinite translation stabilizer contains a translate of a positive-dimensional
  abelian subvariety through each of its rational points.
* `TauCeti.AlgebraicGeometry.AbelianVariety.finite_translationStabilizer`: a nonempty closed set
  that contains no translate of a positive-dimensional abelian subvariety has finite translation
  stabilizer.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_transporterIdeal_subschemeι`: under the same
  condition on its support, the closed transporter of a closed subscheme into itself is finite.

## References

* J. Caro and H. Pasten, *A Chabauty–Coleman bound for surfaces*, Lemma 5.1 and its proof, p. 16.
* D. Mumford, *Abelian Varieties*, §6, Application 1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open GroupScheme

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (A : AbelianVariety K)

/-- **Groups with zero-dimensional closure are finite.** A subgroup of rational points of an
abelian variety over an algebraically closed field is finite when the identity component of its
reduced Zariski closure has dimension zero. -/
theorem finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero
    (H : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))
    (h : (A.pointSubgroupClosureIdentityComponent H).dim = 0) : Finite H := by
  let C := ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H
  let G : Grp (Over (Spec (.of K))) := C.val
  -- The identity component of the closure is a point.
  have hB : Subsingleton (A.pointSubgroupClosureIdentityComponent H).toOver.left :=
    (topologicalKrullDim_eq_zero_iff_subsingleton).mp h
  rw [pointSubgroupClosureIdentityComponent_toOver] at hB
  have he : (connectedComponent (Over.pointValue η[G.X])).Subsingleton := by
    rw [← G.range_identityComponentι]
    exact Set.subsingleton_range _
  -- Every point of `H` lifts to a rational point of the closure.
  have hlift : ∀ h : H, ∃ q : 𝟙_ (Over (Spec (.of K))) ⟶ G.X, q ≫ C.val.arrow.hom.hom = h :=
    fun h ↦ (ClosedSubgroupScheme.exists_comp_ofPointSubgroup_arrow_iff (G := Grp.mk A.toOver)
      H).2 (subset_closure ⟨h, h.property, rfl⟩)
  choose q hq using hlift
  refine Finite.of_injective (fun h ↦ (Over.pointValue (q h) : ConnectedComponents G.X.left))
    fun h₁ h₂ h₁₂ ↦ ?_
  have hmem := ConnectedComponents.coe_eq_coe'.mp h₁₂
  have hpt := subsingleton_connectedComponent_pointValue he (q h₂) hmem
    mem_connectedComponent
  have := congrArg C.val.arrow.hom.hom.left hpt
  rw [← Over.pointValue_comp, ← Over.pointValue_comp, hq, hq] at this
  exact Subtype.ext (RationalPoint.point_ext this)

/-- **A positive-dimensional stabilizer gives translates of an abelian subvariety.** Let `Z` be a
closed subset of an abelian variety over an algebraically closed field whose translation
stabilizer is infinite. Then there is a closed abelian subvariety `B` of positive dimension such
that `Z` contains the translate `B + x` for every rational point `x` of `Z`. -/
theorem exists_range_subset_of_infinite_translationStabilizer {Z : Set A.toScheme}
    (hZ : IsClosed Z) (hH : Infinite (translationStabilizer (G := A.toOver) Z)) :
    ∃ (B : AbelianVariety K) (i : B ⟶ A), IsClosedImmersion (Hom.toSchemeHom i) ∧ B.dim ≠ 0 ∧
      ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver, Over.pointValue x ∈ Z →
        Set.range (Hom.toSchemeHom i ≫ (GrpObj.mulRight x).hom.left) ⊆ Z := by
  let H := translationStabilizer (G := A.toOver) Z
  refine ⟨A.pointSubgroupClosureIdentityComponent H, A.pointSubgroupClosureIdentityComponentι H,
    inferInstance, ?_, fun x hx ↦ ?_⟩
  · intro h
    have := finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero A H h
    exact not_finite H
  · rintro _ ⟨b, rfl⟩
    have hb : Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι H) b ∈
        closure (Over.pointValue '' (H : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) := by
      rw [← ClosedSubgroupScheme.range_ofPointSubgroup_arrow (G := Grp.mk A.toOver)]
      have := range_pointSubgroupClosureIdentityComponentι A H ▸ Set.mem_range_self b
      obtain ⟨c, -, hc⟩ := this
      exact ⟨c, hc⟩
    exact closure_pointValue_translationStabilizer_subset hZ hx hb

/-- **Finite translation stabilizers.** A closed subset of an abelian variety over an
algebraically closed field that contains no translate of a positive-dimensional closed abelian
subvariety has finite translation stabilizer. This is the first step of the effective divisor
criterion for ampleness, applied to the support of an effective divisor. -/
theorem finite_translationStabilizer {Z : Set A.toScheme} (hZ : IsClosed Z) (hne : Z.Nonempty)
    (hno : ∀ (B : AbelianVariety K) (i : B ⟶ A), IsClosedImmersion (Hom.toSchemeHom i) →
      B.dim ≠ 0 → ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
        ¬ Set.range (Hom.toSchemeHom i ≫ (GrpObj.mulRight x).hom.left) ⊆ Z) :
    Finite (translationStabilizer (G := A.toOver) Z) := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨B, i, hi, hB, hsub⟩ := exists_range_subset_of_infinite_translationStabilizer A hZ hfin
  -- The nonempty closed set `Z` has a rational point.
  obtain ⟨p, hp, hpZ⟩ := hZ.isLocallyClosed.exists_rationalPoint_mem A.toOver.hom hne
  exact hno B i hi hB (Over.homMk p hp) (hsub _ hpZ)

/-- **The translation stabilizer of a divisor is finite.** Let `D` be a closed subscheme of an
abelian variety `A` over an algebraically closed field, for instance an effective divisor, whose
support is nonempty and contains no translate of a positive-dimensional closed abelian
subvariety. Then the closed transporter of `D` into itself under translations, a closed subscheme
of `A` that keeps its nilpotent structure, is finite over `K`. Its closed points are rational
points of the finite translation stabilizer of the support, and a Jacobson scheme with finitely
many closed points is finite. -/
theorem isFinite_transporterIdeal_subschemeι (D : A.toScheme.IdealSheafData)
    (hne : (D.support : Set A.toScheme).Nonempty)
    (hno : ∀ (B : AbelianVariety K) (i : B ⟶ A), IsClosedImmersion (Hom.toSchemeHom i) →
      B.dim ≠ 0 → ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
        ¬ Set.range (Hom.toSchemeHom i ≫ (GrpObj.mulRight x).hom.left) ⊆ D.support) :
    IsFinite ((letI := ModObj.regular A.toOver
      SchemeAction.transporterIdeal A.toOver
        (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ A.toOver.hom) ⟶ A.toOver)
          D).subschemeι ≫ A.toOver.hom) := by
  let _ : ModObj A.toOver A.toOver := ModObj.regular A.toOver
  have : IsNoetherian A.toScheme := { }
  set T := SchemeAction.transporterIdeal A.toOver
    (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ A.toOver.hom) ⟶ A.toOver) D
  let X : Over (Spec (.of K)) := Over.mk (T.subschemeι ≫ A.toOver.hom)
  have : LocallyOfFiniteType X.hom := by
    dsimp only [X, Over.mk_hom]
    infer_instance
  -- Every closed point of the transporter is a rational point of the stabilizer of the support.
  let φ : closedPoints T.subscheme → translationStabilizer (G := A.toOver) (D.support : Set _) :=
    fun p ↦ ⟨RationalPoint.pointOfClosedPoint (A := X) p.val (mem_closedPoints_iff.mp p.property) ≫
        Over.homMk T.subschemeι rfl,
      mem_translationStabilizer_of_transporterIdeal_le_ker D
        ((Scheme.IdealSheafData.ker_subschemeι T).symm.le.trans
          (Scheme.Hom.le_ker_comp _ T.subschemeι))⟩
  have hpt : ∀ x hx, Over.pointValue (RationalPoint.pointOfClosedPoint (A := X) x hx) = x :=
    fun x hx ↦ RationalPoint.pointOfClosedPoint_apply x hx _
  have hφ : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun y ↦ Over.pointValue y.val) hpq
    simp only [φ, Over.pointValue_comp, Over.homMk_left, hpt] at h
    exact Subtype.ext (T.subschemeι.isClosedEmbedding.injective h)
  have := finite_translationStabilizer A D.support.isClosed hne hno
  have hfin : (closedPoints T.subscheme).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective φ hφ)
  -- In the Jacobson scheme `T` the finitely many closed points form a dense closed set.
  have : JacobsonSpace T.subscheme := LocallyOfFiniteType.jacobsonSpace X.hom
  have huniv : closedPoints T.subscheme = Set.univ := by
    have hcl : IsClosed (closedPoints T.subscheme) := by
      rw [← Set.biUnion_of_singleton (closedPoints _)]
      exact hfin.isClosed_biUnion fun x hx ↦ hx
    rw [← closure_closedPoints, hcl.closure_eq]
  rw [Scheme.Hom.isFinite_iff_forall_isClosed_finite_preimage_singleton]
  exact fun _ _ ↦ (huniv ▸ hfin).subset (Set.subset_univ _)

end TauCeti.AlgebraicGeometry.AbelianVariety
