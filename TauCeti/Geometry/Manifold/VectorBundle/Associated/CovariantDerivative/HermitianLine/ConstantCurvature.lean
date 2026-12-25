/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine.Unitary
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# The value of a constant central curvature is fixed by the degree

Let `P → B` be a smooth principal `G`-bundle, let `φ` be a real two-form on the base, such as a
volume form of a surface, and let `ξ` be a vector of the Lie algebra. A connection form `A` on `P`
has the constant curvature `ξ` with respect to `φ` when `F_A = π^* φ ⊗ ξ`; the connections with
`ξ = 0` are the flat ones. This file computes which `ξ` are compatible with the topology of `P`.

* For every continuous character `χ : G → U(1)`, with real weight `χ_* ξ = Im (ι_* (dχ ξ))`, and
  every smooth map `g` from a closed oriented surface `N`, rank-one Chern–Weil gives
  `χ_* ξ · ∫_N g^* φ = -2π ⟨e(P ×_G ℂ_χ), g_*[N]⟩`
  (`groupLieAlgebraWeight_mul_integralTopForm_eq_neg_two_pi_mul_eulerClass_characterLine`, in the
  namespace `TauCeti.AssociatedBundle`).
* For `G = U(n)` and the determinant character, let the curvature be the imaginary scalar
  `ξ = i t · 1`. Then `n t ∫_N g^* φ = -2π d`, where `d = ⟨e(det P), g_*[N]⟩` is the degree of the
  determinant line
  (`card_mul_mul_integralTopForm_eq_neg_two_pi_mul_eulerClass_unitary`, in the same namespace). So
  over a closed oriented surface `B` with volume form `φ` there is one compatible constant central
  curvature level, `t = -2π d / (n ∫_B φ)`
  (`eq_neg_two_pi_mul_eulerClass_div_of_gaugeCurvature_eq_unitary`, in the same namespace), and it
  is nonzero for a bundle of nonzero degree.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (connections with constant central curvature).
-/

public section

noncomputable section

open Bundle Module
open Matrix.UnitaryGroup (detCircleSmoothHom)
open TauCeti.ManifoldTotalSpace (proj)
open scoped ContDiff Manifold Real

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  finrank_real_complex_fact'

namespace TauCeti.AssociatedBundle

variable {B : Type} {P : B → Type}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {X N : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N] [CompactSpace N]

section Character

variable {G : Type}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {χ : G →ₜ* Circle}

/-- **The value of a constant curvature is fixed by the degrees of the lines of characters.** If
`F_A = π^* φ ⊗ ξ` for a real two-form `φ` on the base and a fixed vector `ξ` of the Lie algebra,
then for every continuous character `χ : G → U(1)` and every smooth map `g` from a closed oriented
surface `N`, the weight `χ_* ξ` of `ξ` satisfies

`χ_* ξ · ∫_N g^* φ = -2π ⟨e(P ×_G ℂ_χ), g_*[N]⟩`,

where the line of `χ` is oriented as a complex line. -/
theorem groupLieAlgebraWeight_mul_integralTopForm_eq_neg_two_pi_mul_eulerClass_characterLine
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    {φ : SmoothForm IB B ℝ 2} {ξ : EG}
    (hF : ∀ (x : ManifoldTotalSpace G P) (v : Fin 2 → TangentSpace (IB.prod IG) x),
      (gaugeCurvature β A).val x v =
        φ.val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) • ξ)
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (o : VectorBundleOrientation (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ)) (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle G P (CharacterLine χ) x),
      b.toBasis.orientation = o x ∧ b 1 = Complex.I • b 0)
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    χ.groupLieAlgebraWeight IG ξ *
        integralTopForm oN (mpullback 𝓘(ℝ, X) IB g φ.val) =
      -(2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)
        (o.eulerClass (CharacterLine.finrank_real_eq_two χ))).down) := by
  rw [← integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_eulerClass_characterLine
    hβ hA hX oN o hJo g, hA.curvaturePairing_eq_mapCoeff_toSpanSingleton hF]
  -- The central curvature form is `χ_* ξ · φ`, and pullback and integration are linear.
  have hφ : SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ
      (χ.groupLieAlgebraWeight IG ξ)) φ = χ.groupLieAlgebraWeight IG ξ • φ := by
    rw [show ContinuousLinearMap.toSpanSingleton ℝ (χ.groupLieAlgebraWeight IG ξ) =
        χ.groupLieAlgebraWeight IG ξ • ContinuousLinearMap.id ℝ ℝ from
      ContinuousLinearMap.ext fun t ↦ by simp [mul_comm], SmoothForm.mapCoeff_smul_left,
      SmoothForm.mapCoeff_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [hφ, ← SmoothForm.coe_mpullback g g.contMDiff φ, ← SmoothForm.coe_mpullback g g.contMDiff,
    map_smul, ← SmoothForm.integralTopFormₗ_apply, ← SmoothForm.integralTopFormₗ_apply, map_smul,
    smul_eq_mul]

end Character

section Unitary

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type} [Fintype n] [DecidableEq n]
  [TopologicalSpace (TotalSpace (Matrix.unitaryGroup n ℂ) P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle (Matrix.unitaryGroup n ℂ) P] [∀ b, MulAction (Matrix.unitaryGroup n ℂ)ᵐᵒᵖ (P b)]
  [PrincipalBundle (Matrix.unitaryGroup n ℂ) P]
  [ContMDiffFiberBundle ∞ (Matrix.unitaryGroup n ℂ) P IB (Unitary.model (Matrix n n ℂ))]
  {β : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ) →L[ℝ]
    GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ) →L[ℝ]
      GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ)}
  {A : SmoothForm (IB.prod (Unitary.model (Matrix n n ℂ)))
    (ManifoldTotalSpace (Matrix.unitaryGroup n ℂ) P)
    (GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ)) 1}
  (hβ : ∀ a b : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ),
    β a b = ⁅a, b⁆)
  (hA : PrincipalBundle.IsConnectionForm A) {φ : SmoothForm IB B ℝ 2}
  {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ)} {t : ℝ}
  (hξ : (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) = (t * Complex.I) • 1)
  (hF : ∀ (x : ManifoldTotalSpace (Matrix.unitaryGroup n ℂ) P)
    (v : Fin 2 → TangentSpace (IB.prod (Unitary.model (Matrix n n ℂ))) x),
      (gaugeCurvature β A).val x v =
        φ.val (proj (Matrix.unitaryGroup n ℂ) P x) (fun i ↦
          mfderiv (IB.prod (Unitary.model (Matrix n n ℂ))) IB
            (proj (Matrix.unitaryGroup n ℂ) P) x (v i)) • ξ)
  (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
  (o : VectorBundleOrientation
    (CharacterLine (ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n))))
    (AssociatedBundle (Matrix.unitaryGroup n ℂ) P
      (CharacterLine (ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n)))))
    (Fin 2))
  (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle (Matrix.unitaryGroup n ℂ) P
      (CharacterLine (ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n)))) x),
    b.toBasis.orientation = o x ∧ b 1 = Complex.I • b 0)
  (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯)
include hβ hA hξ hF hJo

/-- **The constant central curvature of a unitary bundle is fixed by its degree.** If a connection
form `A` on a principal `U(n)`-bundle `P` has curvature `F_A = π^* φ ⊗ (i t · 1)` for a real
two-form `φ` on the base, then for every smooth map `g` from a closed oriented surface `N`

`n t ∫_N g^* φ = -2π ⟨e(det P), g_*[N]⟩`,

where the determinant line `det P` is oriented as a complex line. -/
theorem card_mul_mul_integralTopForm_eq_neg_two_pi_mul_eulerClass_unitary :
    Fintype.card n * t * integralTopForm oN (mpullback 𝓘(ℝ, X) IB g φ.val) =
      -(2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)
        (o.eulerClass (CharacterLine.finrank_real_eq_two _))).down) := by
  have h : (ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n))).groupLieAlgebraWeight
      (Unitary.model (Matrix n n ℂ)) ξ = Fintype.card n * t := by
    rw [Matrix.UnitaryGroup.groupLieAlgebraWeight_ofClass_detCircleSmoothHom, hξ,
      Matrix.trace_smul, Matrix.trace_one]
    simp [mul_comm]
  rw [← h]
  exact groupLieAlgebraWeight_mul_integralTopForm_eq_neg_two_pi_mul_eulerClass_characterLine hβ hA
    hF hX oN o hJo g

/-- **The compatible constant central curvature level.** If the connection form `A` on a principal
`U(n)`-bundle, `n ≠ 0`, has curvature `F_A = π^* φ ⊗ (i t · 1)`, and `φ` has nonzero integral over
a closed oriented surface `g : N → B`, then `t = -2π d / (n ∫_N g^* φ)`, where
`d = ⟨e(det P), g_*[N]⟩` is the degree of the determinant line. In particular `t ≠ 0` when
`d ≠ 0`. -/
theorem eq_neg_two_pi_mul_eulerClass_div_of_gaugeCurvature_eq_unitary [Nonempty n]
    (hφ : integralTopForm oN (mpullback 𝓘(ℝ, X) IB g φ.val) ≠ 0) :
    t = -(2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)
        (o.eulerClass (CharacterLine.finrank_real_eq_two _))).down) /
      (Fintype.card n * integralTopForm oN (mpullback 𝓘(ℝ, X) IB g φ.val)) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by simp
  rw [eq_div_iff (mul_ne_zero hn hφ),
    ← card_mul_mul_integralTopForm_eq_neg_two_pi_mul_eulerClass_unitary hβ hA hξ hF hX oN o hJo g]
  ring

end Unitary

end TauCeti.AssociatedBundle
