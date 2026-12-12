/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.Equation
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection

/-!
# The trivial connection

Let `P` be a smooth principal `G`-bundle and `f` a smooth map from its total space to `G` which
intertwines the right action with right multiplication, `f (x · g) = f x * g`, such as the second
coordinate of the trivial bundle `B × G`, or the fibre coordinate of a global trivialization. Then
the pullback `f^* θ` of the left Maurer–Cartan form `θ` of `G` (`TauCeti.leftMaurerCartanForm`)
is a connection form (`TauCeti.PrincipalBundle.isConnectionForm_mpullback_leftMaurerCartanForm`).
Indeed `f` carries the fundamental vector field `ξ♯` to the left-invariant vector field of `ξ`, on
which `θ` takes the value `ξ`, and right translation by `g` to right translation by `g`, which
transforms `θ` by `Ad(g⁻¹)`. By the Maurer–Cartan equation `dθ + ½ [θ ∧ θ] = 0`, this connection
is flat (`TauCeti.gaugeCurvature_mpullback_leftMaurerCartanForm`).

On the trivial bundle `B × G`, with `G` acting on the fibres by right multiplication, the fibre
coordinate `(b, g) ↦ g` is such a map
(`TauCeti.PrincipalBundle.snd_diffeomorphProd_op_smul`), and the pullback of `θ` along it is the
**trivial connection** `pr₂^* θ` (`TauCeti.PrincipalBundle.trivialConnectionForm`). It is a
connection form (`TauCeti.PrincipalBundle.isConnectionForm_trivialConnectionForm`) and its
curvature vanishes (`TauCeti.PrincipalBundle.gaugeCurvature_trivialConnectionForm`).

## Main definitions

* `TauCeti.PrincipalBundle.trivialConnectionForm`: the trivial connection `pr₂^* θ` on `B × G`.

## Main results

* `TauCeti.PrincipalBundle.isConnectionForm_mpullback_leftMaurerCartanForm`: the pullback of the
  Maurer–Cartan form along an equivariant map to `G` is a connection form.
* `TauCeti.PrincipalBundle.isConnectionForm_trivialConnectionForm`: the trivial connection is a
  connection form.
* `TauCeti.PrincipalBundle.gaugeCurvature_trivialConnectionForm`: the trivial connection is flat.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections; the canonical flat connection of the product bundle).
-/

public section

noncomputable section

open Bundle MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]

section Equivariant

variable {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- **Connections from equivariant maps to the group.** For a smooth map `f` from the total space
to `G` with `f (x · g) = f x * g`, the pullback `f^* θ` of the left Maurer–Cartan form is a
connection form. -/
theorem isConnectionForm_mpullback_leftMaurerCartanForm {f : ManifoldTotalSpace G P → G}
    (hf : ContMDiff (IB.prod IG) IG ∞ f) (hfg : ∀ x (g : G), f (op g • x) = f x * g) :
    IsConnectionForm (SmoothForm.mpullback f hf (leftMaurerCartanForm IG G)) := by
  refine ⟨fun x ξ ↦ ?_, fun g x v ↦ ?_⟩
  · rw [SmoothForm.mpullback_apply_one, mfderiv_rightFundamentalVectorField_of_apply_op_smul
      ((hf x).mdifferentiableAt (by simp)) (hfg x) ξ,
      leftMaurerCartanForm_apply_mulInvariantVectorField]
  · rw [SmoothForm.mpullback_apply_one, SmoothForm.mpullback_apply_one,
      mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul g ((hf x).mdifferentiableAt (by simp))
        ((hf _).mdifferentiableAt (by simp)) (Filter.Eventually.of_forall fun y ↦ hfg y g) v,
      hfg x g, leftMaurerCartanForm_apply_mfderiv_mul_right]

end Equivariant

/-! ### The trivial bundle -/

section Trivial

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
/-- The fibre coordinate `(b, g) ↦ g` of the trivial bundle `B × G` turns the right action into
right multiplication. -/
theorem snd_diffeomorphProd_op_smul {n : ℕ∞ω} (x : ManifoldTotalSpace G (Bundle.Trivial B G))
    (g : G) :
    (ManifoldTotalSpace.diffeomorphProd n B G IB IG (op g • x)).2 =
      (ManifoldTotalSpace.diffeomorphProd n B G IB IG x).2 * g := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.diffeomorphProd_homeomorph,
    ManifoldTotalSpace.diffeomorphProd_homeomorph]
  exact op_smul_eq_mul g p.snd

variable (B G IB IG) in
/-- The **trivial connection** `pr₂^* θ` on the trivial principal bundle `B × G`: the pullback of
the left Maurer–Cartan form of `G` along the fibre coordinate `(b, g) ↦ g`. -/
def trivialConnectionForm :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1 :=
  SmoothForm.mpullback _
    (contMDiff_snd.comp (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff)
    (leftMaurerCartanForm IG G)

variable (B G IB IG) in
/-- The trivial connection on `B × G` is the pullback of the left Maurer–Cartan form along the
fibre coordinate `(b, g) ↦ g`. -/
theorem trivialConnectionForm_def :
    trivialConnectionForm B G IB IG =
      SmoothForm.mpullback (fun x ↦ (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG x).2)
        (contMDiff_snd.comp (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff)
        (leftMaurerCartanForm IG G) :=
  (rfl)

/-- The trivial connection on `B × G` is a connection form. -/
theorem isConnectionForm_trivialConnectionForm :
    IsConnectionForm (trivialConnectionForm B G IB IG) := by
  rw [trivialConnectionForm_def]
  exact isConnectionForm_mpullback_leftMaurerCartanForm _ snd_diffeomorphProd_op_smul

/-- **The trivial connection is flat.** For the bracket `β` of the Lie algebra, the curvature of
the trivial connection on `B × G` vanishes. -/
theorem gaugeCurvature_trivialConnectionForm [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    gaugeCurvature β (trivialConnectionForm B G IB IG) = 0 := by
  rw [trivialConnectionForm_def]
  exact gaugeCurvature_mpullback_leftMaurerCartanForm hβ _

end Trivial

end TauCeti.PrincipalBundle
