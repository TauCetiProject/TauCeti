/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation.Stabilizer
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Finite translation stabilizers on abelian varieties

Let `A` be an abelian variety over an algebraically closed field `K` and `Z` a nonempty closed
subset of `A`, for instance the support of an effective divisor. This file proves the first step
of the effective divisor criterion for ampleness: if `Z` contains no translate of a
positive-dimensional abelian subvariety, then the group of rational points `x` with `x + Z = Z`
is finite.

If the stabilizer `H` is infinite, the identity component `B` of its reduced Zariski closure has
positive dimension
(`AbelianVariety.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero`).
On the other hand, for a rational point `x` of `Z`, the condition `h * x ∈ Z` on `h` is closed
and holds on `H`, so it holds on the closure of `H` and in particular on `B`: the translate
`B + x` lies in `Z`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_range_subset_of_infinite_translationStabilizer`,
over any perfect field). A nonempty closed set over an algebraically closed field has a rational
point, which gives the finiteness criterion.

Finiteness of the stabilizer of the support implies finiteness of a scheme-theoretic variant. For
a closed subscheme `D`, for instance an effective divisor, whose support is nonempty and contains no
translate of a positive-dimensional closed abelian subvariety, the closed transporter of `D` into
itself, with its nilpotent structure, is finite over `K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_transporterIdeal_subschemeι_comp`). Its rational
points lie in the stabilizer of the support and may form a smaller subgroup, since they preserve the
scheme structure of `D` and not only its support.

The remaining steps of the criterion, that the kernel of the Mumford map of `O(D)` is finite, by
showing that its reduced identity component stabilizes `D`, and that the resulting nondegenerate
effective line bundle is ample, need the theorem of the square and Riemann–Roch and are not
treated here.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_range_subset_of_infinite_translationStabilizer`:
  a closed set with infinite translation stabilizer contains a translate of a positive-dimensional
  abelian subvariety through each of its rational points.
* `TauCeti.AlgebraicGeometry.AbelianVariety.finite_translationStabilizer`: a nonempty closed set
  that contains no translate of a positive-dimensional abelian subvariety has finite translation
  stabilizer.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_transporterIdeal_subschemeι_comp`: if the
  support of a closed subscheme is nonempty and contains no translate of a positive-dimensional
  abelian subvariety, the closed transporter of the subscheme into itself is finite.

## References

* J. Caro and H. Pasten, *A Chabauty–Coleman bound for surfaces*, Lemma 5.1 and its proof, p. 16.
* D. Mumford, *Abelian Varieties*, §6, Application 1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open GroupScheme

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- **A positive-dimensional stabilizer gives translates of an abelian subvariety.** Let `Z` be a
closed subset of an abelian variety over a perfect field whose translation stabilizer is infinite.
Then there is a closed abelian subvariety `B` of positive dimension such that `Z` contains the
translate `B + x` for every rational point `x` of `Z`. -/
theorem exists_range_subset_of_infinite_translationStabilizer [PerfectField K]
    {Z : Set A.toScheme} (hZ : IsClosed Z)
    (hH : Infinite (translationStabilizer (G := A.toOver) Z)) :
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

variable [IsAlgClosed K]

/-- **Finite translation stabilizers.** A nonempty closed subset of an abelian variety over an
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

/-- **The self-transporter of a closed subscheme is finite.** Let `D` be a closed subscheme of an
abelian variety `A` over an algebraically closed field, for instance an effective divisor, whose
support is nonempty and contains no translate of a positive-dimensional closed abelian
subvariety. Then the composite of the closed immersion of the closed transporter of `D` into
itself under translations, a closed subscheme of `A` that keeps its nilpotent structure, with the
structure morphism of `A` is finite: the transporter is finite over `K`. -/
theorem isFinite_transporterIdeal_subschemeι_comp (D : A.toScheme.IdealSheafData)
    (hne : (D.support : Set A.toScheme).Nonempty)
    (hno : ∀ (B : AbelianVariety K) (i : B ⟶ A), IsClosedImmersion (Hom.toSchemeHom i) →
      B.dim ≠ 0 → ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
        ¬ Set.range (Hom.toSchemeHom i ≫ (GrpObj.mulRight x).hom.left) ⊆ D.support) :
    IsFinite ((letI := ModObj.regular A.toOver
      SchemeAction.transporterIdeal A.toOver
        (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ A.toOver.hom) ⟶ A.toOver)
          D).subschemeι ≫ A.toOver.hom) :=
  isFinite_transporterIdeal_subschemeι_comp_of_finite D
    (finite_translationStabilizer A D.support.isClosed hne hno)

end TauCeti.AlgebraicGeometry.AbelianVariety
