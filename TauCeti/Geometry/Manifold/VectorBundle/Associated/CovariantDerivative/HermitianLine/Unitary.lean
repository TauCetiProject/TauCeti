/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine

/-!
# Flat unitary bundles have determinant lines of degree zero

Let `P → B` be a smooth principal `U(n)`-bundle, `U(n) = Matrix.unitaryGroup n ℂ` with its Lie
group structure as the unitary group of the matrices with the `ℓ²` operator norm. Its
**determinant line** is the complex line bundle `det P = P ×_{U(n)} ℂ_det` of the determinant
character `det : U(n) → U(1)` (`Matrix.UnitaryGroup.detCircleContinuousHom`), and the degree of
`P` over a closed oriented surface is the degree of its determinant line: the Euler number of
`det P`, oriented as a complex line, evaluated on the fundamental class.

This file proves that a principal `U(n)`-bundle carrying a flat connection has determinant line of
degree zero on every closed oriented surface mapped into the base
(`evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_unitary`, in the namespace
`TauCeti.AssociatedBundle`). So over a closed oriented surface, a principal `U(n)`-bundle of
nonzero degree carries no flat connection. This is the flat case of the rank-one Chern–Weil
formula for the line of a character
(`integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_eulerClass_characterLine`, in the
same namespace). For the determinant, the real weight `ξ ↦ Im (ι_* (d det ξ))` whose central
curvature form enters that formula is the trace read as a real number: on the skew-Hermitian
matrices it is `X ↦ Im (trace X)`
(`Matrix.UnitaryGroup.groupLieAlgebraWeight_detCircleContinuousHom`).

As in `TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant`, the statements are made with
`open scoped Matrix.Norms.L2Operator` and the local instance `Matrix.l2OpNormedAlgebraReal`.

## Main results

* `Matrix.UnitaryGroup.groupLieAlgebraWeight_detCircleContinuousHom`: the real weight of the
  determinant is the imaginary part of the trace.
* `evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_unitary`, in the namespace
  `TauCeti.AssociatedBundle`: a principal `U(n)`-bundle with a flat connection has determinant line
  of degree zero on every closed oriented surface.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans. Roy.
  Soc. London Ser. A 308 (1983), 523–615 (flat unitary connections exist only on bundles of
  degree zero).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter XII (Chern–Weil theory).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField finrank_real_complex_fact'

namespace Matrix.UnitaryGroup

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The real weight of the determinant is the imaginary part of the trace.** Under the
identification `TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of `U(n)` with the
skew-Hermitian matrices `𝔲(n)`, the real weight `ξ ↦ Im (ι_* (d det ξ))` of the determinant
`U(n) → U(1)` (`ContinuousMonoidHom.groupLieAlgebraWeight`) sends `X` to `Im (trace X)`. As
`trace X` is imaginary, this is the trace read as a real number. -/
theorem groupLieAlgebraWeight_detCircleContinuousHom
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) :
    (detCircleContinuousHom : unitaryGroup n ℂ →ₜ* Circle).groupLieAlgebraWeight
        (Unitary.model (Matrix n n ℂ)) ξ =
      (trace (TauCeti.unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ)).im := by
  -- The circle-valued determinant read in `ℂ` is the inclusion `Circle → ℂ` after `detCircle`.
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hdet : MDifferentiableAt (Unitary.model (Matrix n n ℂ)) (𝓡 1)
      (detCircle : unitaryGroup n ℂ → Circle) 1 :=
    contMDiff_detCircle.mdifferentiableAt (by simp)
  rw [ContinuousMonoidHom.groupLieAlgebraWeight_apply, TauCeti.imCircleLieAlgebra_apply,
    MonoidHom.groupLieAlgebraMap_apply]
  rw [coe_toMonoidHom_detCircleContinuousHom,
    ← mvfderiv_comp_apply_of_eq (1 : unitaryGroup n ℂ) hcoe hdet (map_one _),
    ← mfderiv_coe_detCircle_one]
  -- `mvfderiv` of a map into `ℂ` is its `mfderiv`, read through the identity cast
  -- `NormedSpace.fromTangentSpace`.
  rfl

end Matrix.UnitaryGroup

namespace TauCeti.AssociatedBundle

variable {n : Type} [Fintype n] [DecidableEq n]
  {B : Type} {P : B → Type}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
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
  {X N : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N] [CompactSpace N]

/-- **A flat unitary bundle has determinant line of degree zero on every closed surface.** Let
`P → B` be a smooth principal `U(n)`-bundle and `det P = P ×_{U(n)} ℂ_det` its determinant line,
oriented as a complex line by `o`: each fibre has an orthonormal basis `(e, i e)` positive for
`o`. If `P` carries a flat connection form `A`, then `⟨e(det P), g_*[N]⟩ = 0` for every smooth map
`g` from a closed oriented surface `N`. In particular, over a closed oriented surface `B`, with `g`
the identity, a principal `U(n)`-bundle of nonzero degree carries no flat connection. -/
theorem evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_unitary
    (hβ : ∀ a b : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ),
      β a b = ⁅a, b⁆)
    (hA : PrincipalBundle.IsConnectionForm A) (hflat : gaugeCurvature β A = 0)
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (o : VectorBundleOrientation
      (CharacterLine (Matrix.UnitaryGroup.detCircleContinuousHom (n := n)))
      (AssociatedBundle (Matrix.unitaryGroup n ℂ) P
        (CharacterLine (Matrix.UnitaryGroup.detCircleContinuousHom (n := n)))) (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle (Matrix.unitaryGroup n ℂ) P
        (CharacterLine (Matrix.UnitaryGroup.detCircleContinuousHom (n := n))) x),
      b.toBasis.orientation = o x ∧
        continuousLinearMap (P := P) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
          (fun g w ↦ (smul_comm g Complex.I w).symm) x (b 0) = b 1)
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    (oN.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.ofClass g) (o.eulerClass (CharacterLine.finrank_real_eq_two _)) = 0 :=
  haveI : FiniteDimensional ℝ
      (GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (Matrix.unitaryGroup n ℂ)) :=
    Unitary.finiteDimensional_model
  evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_characterLine hβ hA hflat hX
    oN o hJo g

end TauCeti.AssociatedBundle
