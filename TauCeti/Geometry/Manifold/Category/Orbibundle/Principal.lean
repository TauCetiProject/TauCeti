/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
public import TauCeti.Geometry.Manifold.Groupoid.Action.InvariantForm
import TauCeti.Geometry.Manifold.Groupoid.Cutoff
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Principal orbibundles and their invariant connections

Let `C` be a Lie groupoid, such as a proper étale presentation of an orbifold, and `G` a Lie group.
A **principal orbibundle** over `C` (`TauCeti.IsPrincipalOrbibundle`) is a smooth principal
`G`-bundle `P` over the objects of `C` together with a smooth action of the arrows on its total
space: an arrow `a : x ⟶ y` maps the fibre over `x` to the fibre over `y`, compatibly with
composition and units, and commutes with the right action of `G`, `a · (z · g) = (a · z) · g`. The
action of the arrows is a `TauCeti.GroupoidAction` of `C` on the projection of the total space,
smooth in the sense of `TauCeti.IsLieGroupoidAction`.

A connection on the orbibundle is a connection form on `P`
(`TauCeti.PrincipalBundle.IsConnectionForm`) which is invariant under the arrows
(`TauCeti.IsLieGroupoidAction.invariantForms`). Over a proper étale Lie groupoid such connections
exist (`TauCeti.IsPrincipalOrbibundle.exists_isConnectionForm_mem_invariantForms`). Forgetting the
arrows, `P` has a connection form `A`, and averaging it over the arrows with a smooth cutoff
function `c` of `C` (`TauCeti.IsLieGroupoidAction.cutoffAverage`) makes it invariant. The average
is still a connection form (`TauCeti.PrincipalBundle.IsConnectionForm.cutoffAverage`).

* **It reproduces the generators.** An arrow `a` carries the orbit map `g ↦ z · g` to the orbit map
  of `a · z`, so it carries the fundamental vector field of `ξ` at `z` to the one at `a · z`, where
  `A` takes the value `ξ`. The weights of the average add up to `1`.
* **It is equivariant.** Right translation `R_g` commutes with the arrows, and the weights depend
  only on the base point. So averaging commutes with `R_g^*`, and it commutes with the linear map
  `Ad(g⁻¹)` of the coefficients.

Every arrow is counted in the average, so the connection is invariant under the full isotropy of
the orbifold, including the arrows that act trivially on the objects.

## Main definitions

* `TauCeti.IsPrincipalOrbibundle`: the arrows of a Lie groupoid act smoothly on a principal bundle
  over its objects, commuting with the structure group.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.cutoffAverage`: the cutoff average of a connection form
  on a principal orbibundle is a connection form.
* `TauCeti.IsPrincipalOrbibundle.exists_isConnectionForm_mem_invariantForms`: every principal
  orbibundle over a proper étale Lie groupoid has an invariant connection form.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.7 (principal bundles over
  Lie groupoids).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, Sections 1 and 2 (connections in principal bundles and their existence).
* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2 (cutoff functions and averaging over
  proper groupoids).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (principal bundles over orbifold
  groupoids).
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite
open scoped ContDiff Manifold

namespace TauCeti

open GroupoidAction ManifoldTotalSpace

variable {E H E' H' EG HG : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  (P : C → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG]

/-- A **principal orbibundle** with structure group `G` over a Lie groupoid `C`: a smooth principal
`G`-bundle `P` over the objects of `C`, whose total space carries a smooth action of the arrows of
`C` along the projection, commuting with the right action of `G`. The action of the arrows is the
instance `GroupoidAction C (proj G P)`; this class asserts its smoothness and compatibility. -/
class IsPrincipalOrbibundle [IsLieGroupoid I J C] [GroupoidAction C (proj G P)] : Prop
    extends IsLieGroupoidAction I J (I.prod IG) (proj G P) where
  /-- The arrows commute with the right action of the structure group. -/
  act_op_smul (a : Quiver.Total C) (g : G) (x : ManifoldTotalSpace G P)
    (h : a.left = proj G P x) :
    act a (op g • x) (h.trans (proj_smul (op g) x).symm) = op g • act a x h

variable {I J IG G P}

section

variable [IsLieGroupoid I J C] [GroupoidAction C (proj G P)] [IsPrincipalOrbibundle I J IG G P]

omit [PrincipalBundle G P] in
include I J IG in
/-- **Right translations are equivariant.** On a principal orbibundle, right translation by an
element of the structure group lies over the identity of the base and commutes with the arrows. -/
theorem IsPrincipalOrbibundle.isEquivariant_op_smul (g : G) :
    IsEquivariant (proj G P) (proj G P) fun x : ManifoldTotalSpace G P ↦ op g • x where
  p_comp x := proj_smul (op g) x
  map_act a x h := (act_op_smul I J IG a g x h).symm

end

namespace PrincipalBundle

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless]
  [PrincipalBundle G P] [Category C] [IsGroupoid C] [TopologicalSpace (Quiver.Total C)]
  [ChartedSpace H' (Quiver.Total C)] [IsManifold J ∞ (Quiver.Total C)] in
/-- The value of a one-form on a generator, with the base point of the orbit map written `x · 1`. -/
private theorem val_apply_mfderiv_op_smul_one
    (A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1) (x : ManifoldTotalSpace G P)
    (ξ : GroupLieAlgebra IG G) :
    A.val (op (1 : G) • x) (fun i ↦ mfderiv IG (I.prod IG) (fun g : G ↦ op g • x) 1 (![ξ] i)) =
      A.val x ![rightFundamentalVectorField (I.prod IG) ξ x] := by
  have hv : (fun i ↦ mfderiv IG (I.prod IG) (fun g : G ↦ op g • x) 1 (![ξ] i) : Fin 1 → E × EG) =
      ![rightFundamentalVectorField (I.prod IG) ξ x] := by
    funext i
    fin_cases i
    exact (rightFundamentalVectorField_apply ξ x).symm
  -- The two sides are the same expression at the base points `x · 1` and `x`.
  exact (congrArg (A.val (op (1 : G) • x) : (Fin 1 → E × EG) → EG) hv).trans
    (congrArg (fun y ↦ (A.val y : (Fin 1 → E × EG) → EG) _) (by rw [op_one, one_smul]))

variable [IsProperEtaleGroupoid I J C] [GroupoidAction C (proj G P)]
  [IsPrincipalOrbibundle I J IG G P] [T2Space (ManifoldTotalSpace G P)]
  [SecondCountableTopology (ManifoldTotalSpace G P)]
  {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The average of a connection form is a connection form.** On a principal orbibundle over a
proper étale Lie groupoid, the average over the arrows of a connection form, for a smooth cutoff
function of the groupoid, again reproduces the generators of the fundamental vector fields and is
equivariant under right translations. By
`TauCeti.IsLieGroupoidAction.cutoffAverage_mem_invariantForms` it is also invariant under the
arrows. -/
theorem IsConnectionForm.cutoffAverage (hA : IsConnectionForm A) {c : C → ℝ}
    (hc : Quiver.IsCutoff c) (hcs : CMDiff ∞ c) :
    IsConnectionForm (IsLieGroupoidAction.cutoffAverage I J (proj G P) hc hcs A) where
  apply_rightFundamentalVectorField x ξ := by
    have hγ : ContMDiff IG (I.prod IG) ∞ fun g : G ↦ op g • x :=
      contMDiff_op_smul.comp (contMDiff_const.prodMk contMDiff_id)
    have h := IsLieGroupoidAction.cutoffAverage_apply_mfderiv (I := I) (J := J) hc hcs A hγ
      (fun g ↦ proj_smul (op g) x) 1 ![ξ]
    rw [← val_apply_mfderiv_op_smul_one, h]
    -- Each arrow moves the orbit map `g ↦ x · g` to the orbit map of the image of `x`.
    have hval (y : ManifoldTotalSpace G P) (β : G → ManifoldTotalSpace G P)
        (hβ : β = fun g ↦ op g • y) :
        A.val (β 1) (fun i ↦ mfderiv IG (I.prod IG) β 1 (![ξ] i)) = ξ := by
      subst hβ
      exact (val_apply_mfderiv_op_smul_one A y ξ).trans (hA.apply_rightFundamentalVectorField y ξ)
    have hf (f : Σ n, (proj G P x ⟶ n)) := congrArg (c f.1 • · : EG → EG) <|
      hval (act (p := proj G P) ⟨_, f.1, f.2⟩ x rfl) _
        (funext fun g ↦ IsPrincipalOrbibundle.act_op_smul I J IG _ g x rfl)
    have hone (e : EG) : ∑ᶠ f : Σ n, (proj G P x ⟶ n), c f.1 • e = e := by
      rw [← finsum_smul, hc.finsum_sigma_eq_one, one_smul]
    exact (finsum_congr hf).trans (hone ξ)
  apply_mfderiv_op_smul g x v := by
    have h := (IsLieGroupoidAction.mpullback_cutoffAverage (I := I) (J := J) hc hcs A
      (IsPrincipalOrbibundle.isEquivariant_op_smul (I := I) (J := J) (IG := IG) (P := P) g)
      (contMDiff_const_smul (op g))).trans ((congrArg _ (hA.mpullback_op_smul g)).trans
        (IsLieGroupoidAction.mapCoeff_cutoffAverage (V := EG) (V' := EG) hc hcs A
          (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)).symm)
    rw [← SmoothForm.mpullback_apply_one _ (contMDiff_const_smul (op g)), h,
      SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)]
    exact RoughForm.mapCoeff_apply (F := EG) (G := EG)
      (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) _ x ![v]

end PrincipalBundle

/-- **Principal orbibundles carry invariant connections.** Every principal orbibundle over a proper
étale Lie groupoid, with Hausdorff second-countable structure group, has a connection form
invariant under all the arrows. -/
theorem IsPrincipalOrbibundle.exists_isConnectionForm_mem_invariantForms
    [IsProperEtaleGroupoid I J C] [GroupoidAction C (proj G P)] [IsPrincipalOrbibundle I J IG G P]
    [T2Space G] [SecondCountableTopology G] :
    ∃ A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1,
      PrincipalBundle.IsConnectionForm A ∧
        A ∈ IsLieGroupoidAction.invariantForms I J (I.prod IG) (proj G P) EG 1 := by
  let := Groupoid.ofIsGroupoid (C := C)
  have : T2Space C := IsLieGroupoid.t2Space_objects (I := I) (J := J)
  have : SecondCountableTopology C := IsLieGroupoid.secondCountableTopology_objects I J C
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  have : T2Space (ManifoldTotalSpace G P) := inferInstanceAs (T2Space (TotalSpace G P))
  have : SecondCountableTopology (ManifoldTotalSpace G P) :=
    inferInstanceAs (SecondCountableTopology (TotalSpace G P))
  have : T2Space (Quiver.Total C) := IsProperEtaleGroupoid.t2Space_arrows I J
  obtain ⟨c, hc, hcs⟩ := Quiver.exists_isCutoff_contMDiff (n := (⊤ : ℕ∞))
    (IsProperEtaleGroupoid.isProperMap_source_target (I := I) (J := J) (C := C))
    (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J))
    (IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := I) (J := J))
  obtain ⟨A, hA⟩ := PrincipalBundle.exists_isConnectionForm (IB := I) (IG := IG) (G := G) (P := P)
  exact ⟨_, hA.cutoffAverage (J := J) hc hcs,
    IsLieGroupoidAction.cutoffAverage_mem_invariantForms hc hcs A⟩

end TauCeti
