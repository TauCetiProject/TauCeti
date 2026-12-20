/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Lift
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Projection
public import TauCeti.Geometry.Lie.Functor

/-!
# The `Spinᶜ` connection form

A `Spinᶜ` structure on a Riemannian manifold `B` gives a principal `Spinᶜ(n)`-bundle `R` with a
smooth map `f : R → P ×_B Q` to the fibre product of an orthonormal frame bundle `P` and the circle
bundle `Q` of the determinant line `L`. The structure group `H` of `P` is `SO(n)` for the oriented
orthonormal frame bundle and `O(n)` for the full one. The map `f` covers the identity of `B` and is
equivariant along a smooth homomorphism `φ : Spinᶜ(n) → H × U(1)`, namely `[s, z] ↦ (π(s), z²)`,
which is a local diffeomorphism at the identity, so that its differential there is an isomorphism
`e : spinᶜ(n) ≃ Lie(H) × u(1)` (`MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt`). A
connection form `A` on `P`, such as the Levi-Civita connection, and a connection form `A'` on `Q`, a
unitary connection on `L`, lift to the **`Spinᶜ` connection form**

`ω = e⁻¹ ∘ f^* (A, A')`

on `R` (`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`), a connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.spinCConnectionForm`). It is the lift of
`TauCeti.PrincipalBundle.FiberProd.liftForm` for `φ`; the principal bundles here are arbitrary
smooth principal bundles with these structure groups, and `φ` is arbitrary.

**Changing the connection on the determinant line.** If `φ` sends the central circle
`ι z = [1, z]` to `(1, z²)`, its differential sends the tangent vector `v` of the central circle to
`(0, 2 v)` and the inverse of `e` sends `(0, v)` to the central direction `v / 2`
(`CliffordAlgebra.spinCGroup.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod`). Hence, if
`f` covers the identity of `B`, changing the circle connection `A'` to `A' + π_Q^* a` changes the
`Spinᶜ` connection form by `a / 2` in the central direction
(`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm_add_mpullback_proj`):

`ω_(A' + a) = ω_(A') + (1 / 2) ι_* (π_R^* a)`,

with `ι_*` the differential of `ι`. The factor is the inverse of the derivative `2` of `z ↦ z²`,
not an input. It is the source of the factor `1 / 2` in `∇_(A + a) = ∇_A + a / 2` for the
connection induced on spinors, on which the central circle acts with weight one, while on `L`, on
which it acts with weight two, the induced connection changes by `a`; the induced connections
themselves are not treated in this file.

**Curvature.** Both components of `e` are differentials of homomorphisms, so they preserve
brackets, and the components of the curvature `F_ω` under `e` are the pullbacks `f^* pr₁^* F_A`
and `f^* pr₂^* F_A'` of the curvatures of `A` and `A'`
(`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm`,
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm`): the
rotation part of the curvature of the `Spinᶜ` connection is that of `A`, and its determinant part
that of `A'`.

## Main definitions

* `TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`: the `Spinᶜ` connection form of an
  `H`-connection and a `U(1)`-connection.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.spinCConnectionForm`: it is a connection form.
* `TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm_add_mpullback_proj`: changing the
  `U(1)`-connection by `a` changes the `Spinᶜ` connection form by `a / 2` in the central direction.
* `TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm`,
  `TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm`: the
  rotation and determinant parts of the curvature of the `Spinᶜ` connection form are the
  pullbacks of the curvatures of the `H`- and `U(1)`-connections, with pointwise forms
  `fst_groupLieAlgebraEquivOfIsLocalDiffeomorphAt_gaugeCurvature_spinCConnectionForm` and
  `snd_groupLieAlgebraEquivOfIsLocalDiffeomorphAt_gaugeCurvature_spinCConnectionForm`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra TauCeti.CliffordAlgebra
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {R : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)]
  [∀ b, TopologicalSpace (R b)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) R]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) R IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {P : B → Type*} [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [ContMDiffFiberBundle ∞ H P IB IH]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]
  {f : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R →
    ManifoldTotalSpace (H × Circle) (FiberProd P Q)}
  (φ : ContMDiffMonoidMorphism (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) (IH.prod (𝓡 1)) ∞
    (spinCGroup (realCliffordForm n 0) hQ) (H × Circle))
  (hφ : IsLocalDiffeomorphAt (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) (IH.prod (𝓡 1)) ∞ φ 1)

namespace FiberProd

/-- The **`Spinᶜ` connection form** of a connection form `A` on a principal `H`-bundle `P` and a
connection form `A'` on a principal circle bundle `Q`, along a smooth map `f` from a principal
`Spinᶜ(n)`-bundle `R` into `P ×_B Q`: the lift `e⁻¹ ∘ f^* (A, A')` through the isomorphism
`e : spinᶜ(n) ≃ Lie(H) × u(1)` of Lie algebras, the differential at the identity of a smooth
homomorphism `φ : Spinᶜ(n) → H × U(1)` that is a local diffeomorphism at the identity. For a
`Spinᶜ` structure, `φ` is `[s, z] ↦ (π(s), z²)` into `SO(n) × U(1)` or `O(n) × U(1)`, `P` the
oriented or the full orthonormal frame bundle, `Q` the circle bundle of the determinant line, `A`
the Levi-Civita connection and `A'` a unitary connection on the determinant line. -/
def spinCConnectionForm
    (hf : ContMDiff (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) (IB.prod (IH.prod (𝓡 1))) ∞ f)
    (A : SmoothForm (IB.prod IH) (ManifoldTotalSpace H P) EH 1)
    (A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1 :=
  liftForm hf (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp)) A A'

variable (hf : ContMDiff (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (IH.prod (𝓡 1))) ∞ f)
    (A : SmoothForm (IB.prod IH) (ManifoldTotalSpace H P) EH 1)
    (A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1)

theorem spinCConnectionForm_def :
    spinCConnectionForm φ hφ hf A A' =
      liftForm hf (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp)) A A' :=
  (rfl)

/-- **Changing the connection on the determinant line changes the `Spinᶜ` connection by half.**
If `φ` sends the central circle `[1, z]` to `(1, z²)` and `f` covers the identity of `B`, replacing
the circle connection `A'` by `A' + π_Q^* a` adds to the `Spinᶜ` connection form half of the
pullback `π_R^* a`, read in the central direction through the differential `ι_*` of the central
circle `ι z = [1, z]`:

`ω_(A' + a) = ω_(A') + (1 / 2) ι_* (π_R^* a)`.

The factor `1 / 2` is the inverse of the derivative `2` of the determinant `z ↦ z²` on the central
circle (`CliffordAlgebra.spinCGroup.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod`). -/
theorem spinCConnectionForm_add_mpullback_proj
    (hφι : ∀ z, φ (spinCGroup.ofCircle (realCliffordForm n 0) hQ z) = (1, z ^ 2))
    (hproj : ∀ x, ManifoldTotalSpace.proj _ (FiberProd P Q) (f x) =
      ManifoldTotalSpace.proj _ R x)
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    spinCConnectionForm φ hφ hf A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle Q IB (𝓡 1)) a) =
      spinCConnectionForm φ hφ hf A A' +
        SmoothForm.mapCoeff
          ((2 : ℝ)⁻¹ • (spinCGroup.ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1)
            (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
          (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ _ R IB _) a) := by
  refine (liftForm_add_mpullback_proj_right hf _ A A' hproj a).trans ?_
  congr 3
  ext v : 1
  exact (spinCGroup.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod n hQ hφ hφι v).trans
    (map_smul _ _ _)

/-! ### The curvature of the `Spinᶜ` connection form -/

variable [CompleteSpace EH]
  {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
    realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
  {β : EH →L[ℝ] EH →L[ℝ] EH}
  {β' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}

/-- **The rotation part of the curvature of a `Spinᶜ` connection.** The `Lie(H)`-component, under
`e : spinᶜ(n) ≃ Lie(H) × u(1)`, of the curvature of the `Spinᶜ` connection form of `A` and `A'` is
the pullback `f^* pr₁^* F_A` of the curvature of the `H`-connection `A`. Here `βK` and `β` are the
brackets of `spinᶜ(n)` and `Lie(H)`, read on the model spaces. -/
theorem mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : GroupLieAlgebra IH H, β a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) (G := EH)
        ((ContinuousLinearMap.fst ℝ _ _).comp
          (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ
            (by simp)).toContinuousLinearMap)
        (gaugeCurvature βK (spinCConnectionForm φ hφ hf A A')) =
      SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (gaugeCurvature β A)) :=
  -- The brackets live on the Lie algebras, which are the model spaces; the chain is assembled
  -- with `trans` because `rw` does not match across these type synonyms.
  mapCoeff_fst_comp_gaugeCurvature_liftForm hf _ A A' fun a b ↦
    (congrArg (fun y ↦ (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ
        (by simp) y).1) (hβK a b)).trans
      (((congrArg Prod.fst (φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_lie hφ _ a b)).trans
        (GroupLieAlgebra.fst_lie _ _)).trans (hβ _ _).symm)

/-- **The determinant part of the curvature of a `Spinᶜ` connection.** The `u(1)`-component, under
`e : spinᶜ(n) ≃ Lie(H) × u(1)`, of the curvature of the `Spinᶜ` connection form of `A` and `A'` is
the pullback `f^* pr₂^* F_A'` of the curvature of the circle connection `A'`. Here `βK` and `β'`
are the brackets of `spinᶜ(n)` and `u(1)`, read on the model spaces. -/
theorem mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1)) ((ContinuousLinearMap.snd ℝ _ _).comp
          (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ
            (by simp)).toContinuousLinearMap)
        (gaugeCurvature βK (spinCConnectionForm φ hφ hf A A')) =
      SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (gaugeCurvature β' A')) :=
  mapCoeff_snd_comp_gaugeCurvature_liftForm hf _ A A' fun a b ↦
    (congrArg (fun y ↦ (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ
        (by simp) y).2) (hβK a b)).trans
      (((congrArg Prod.snd (φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_lie hφ _ a b)).trans
        (GroupLieAlgebra.snd_lie _ _)).trans (hβ' _ _).symm)

/-- The rotation part of the curvature of a `Spinᶜ` connection, at a point `p` of `R` and tangent
vectors `w`: the `Lie(H)`-component of `e (F_ω(w))` is `(f^* pr₁^* F_A)(w)`. -/
theorem fst_groupLieAlgebraEquivOfIsLocalDiffeomorphAt_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : GroupLieAlgebra IH H, β a b = ⁅a, b⁆)
    (p : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)
    (w : Fin 2 → TangentSpace (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) p) :
    (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp)
        ((gaugeCurvature βK (spinCConnectionForm φ hφ hf A A')).val p w)).1 =
      (SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (gaugeCurvature β A))).val p w := by
  -- `SmoothForm.mapCoeff` is not exposed for unfolding, and `rw [SmoothForm.coe_mapCoeff]` does
  -- not match the coefficient map into the Lie algebra of `H`, so both components read the
  -- identity of forms at `p` and `w` through `Eq.trans`, which unifies up to definitional equality.
  have h := (SmoothForm.coe_mapCoeff _ _).symm.trans (congrArg Subtype.val
    (mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm φ hφ hf A A' hβK hβ))
  exact (RoughForm.mapCoeff_apply _ _ p w).symm.trans (DFunLike.congr_fun (congrFun h p) w)

/-- The determinant part of the curvature of a `Spinᶜ` connection, at a point `p` of `R` and
tangent vectors `w`: the `u(1)`-component of `e (F_ω(w))` is `(f^* pr₂^* F_A')(w)`. -/
theorem snd_groupLieAlgebraEquivOfIsLocalDiffeomorphAt_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆)
    (p : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)
    (w : Fin 2 → TangentSpace (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) p) :
    (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp)
        ((gaugeCurvature βK (spinCConnectionForm φ hφ hf A A')).val p w)).2 =
      (SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (gaugeCurvature β' A'))).val p w := by
  -- Read off as in the rotation part.
  have h := (SmoothForm.coe_mapCoeff _ _).symm.trans (congrArg Subtype.val
    (mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm φ hφ hf A A' hβK hβ'))
  exact (RoughForm.mapCoeff_apply _ _ p w).symm.trans (DFunLike.congr_fun (congrFun h p) w)

end FiberProd

namespace IsConnectionForm

variable [∀ b, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (R b)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) R]
  [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P] [∀ b, MulAction Circleᵐᵒᵖ (Q b)]
  [PrincipalBundle Circle Q]

/-- **The `Spinᶜ` connection form is a connection form.** If `f` is smooth and equivariant along
`φ`, then the `Spinᶜ` connection form of connection forms on the principal `H`-bundle and on the
circle bundle is a connection form on the principal `Spinᶜ(n)`-bundle. -/
theorem spinCConnectionForm
    {A : SmoothForm (IB.prod IH) (ManifoldTotalSpace H P) EH 1}
    {A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) (IB.prod (IH.prod (𝓡 1))) ∞ f)
    (hfφ : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) (x : ManifoldTotalSpace _ R),
      f (op g • x) = op (φ g) • f x) :
    IsConnectionForm (FiberProd.spinCConnectionForm φ hφ hf A A') :=
  hA.liftForm hA' φ.toMonoidHom hf hfφ _
    (MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt _ _ _)

end IsConnectionForm

end TauCeti.PrincipalBundle
