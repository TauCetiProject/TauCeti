/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Character
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.SurfaceIntegral
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Analysis.Complex.Inner

/-!
# Rank-one Chern–Weil for principal bundles through a complex plane representation

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, and let `G` act smoothly,
linearly and isometrically on a real inner product plane `F` (`finrank ℝ F = 2`), commuting with a
skew-adjoint complex structure `J₀` on `F`. The basic example is a principal circle bundle and the
circle acting on `ℂ` by multiplication, with `J₀` multiplication by `i`; more generally `G` may act
on `ℂ` through a character `G → U(1)`. Suppose that the infinitesimal action of the Lie algebra has
the form

`ξ_F = L(ξ) J₀`

for a linear form `L` on the Lie algebra (for the circle acting on `ℂ` by multiplication, `L` reads
its Lie algebra `iℝ` as `ℝ`). Such an `L` is invariant under the adjoint
action (`TauCeti.apply_adjointContinuousLinearMap_eq_of_fundamentalLinearMap_eq_smul`), since
`(Ad_g ξ)_F = g ξ_F g⁻¹` and `J₀` commutes with `g`. So the image `c_L(A) = ⟨L, F_A⟩_B` of the
curvature of `A` descends to a closed real two-form on the base
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`).

This file identifies `c_L(A)` with the curvature form of the plane bundle `V = P ×_G F`, and
evaluates its integrals over closed surfaces by the Euler class of `V`:

* **A Hermitian line.** `J₀` descends to a smooth field `J` of skew-adjoint complex structures on
  `V`, and the covariant derivative `∇` induced by `A`
  (`TauCeti.AssociatedBundle.covariantDerivative`) is metric, so `(V, J, ∇)` is a Hermitian line
  (`TauCeti.AssociatedBundle.isHermitianLine_covariantDerivative`).
* **Its curvature.** The curvature of `∇` is `ρ_*(F_A)`
  (`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`), which here
  is `R(a, b) = c_L(A)(a, b) J`
  (`TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_eq_smul`). So the real curvature
  form `f` of the Hermitian line, with `R = f J`, is `c_L(A)`
  (`TauCeti.AssociatedBundle.lineCurvatureForm_covariantDerivative`).
* **Chern–Weil.** For a smooth map `g : N → B` from a closed oriented surface, and `V` oriented
  as a complex line by the frames `(v, J v)`,

  `∫_N g^* c_L(A) = -2π ⟨e(V), g_*[N]⟩`

  (`TauCeti.AssociatedBundle.`
  `integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`),
  by the rank-one Chern–Weil formula for Hermitian lines
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`).
  So the periods of `c_L(A) / 2π` on closed surfaces mapped into `B` are integers, and do not
  depend on the connection.
* **Flat connections.** If `A` is flat, `F_A = 0`, then `⟨e(V), g_*[N]⟩ = 0` for every such `g`
  (`TauCeti.AssociatedBundle.evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero`).
  Over a closed oriented surface `B` itself, with `g` the identity, this says that if `P` admits a
  flat connection then `⟨e(V), [B]⟩ = 0`: when `V` has nonzero degree, `P` carries no flat
  connection. For a principal `U(1)`-bundle and its line `P ×_{U(1)} ℂ` this is
  `evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_circle`, in the namespace
  `TauCeti.AssociatedBundle`, where the hypotheses on the representation are checked for the circle
  acting on `ℂ` by multiplication.
* **Characters.** More generally, for a continuous character `χ : G → U(1)` the hypotheses hold
  for `G` acting on `ℂ` through `χ` (`TauCeti.CharacterLine`), with `J₀ = i` and `L` the real
  weight `ξ ↦ Im (ι_* (dχ ξ))` of `χ` (`ContinuousMonoidHom.groupLieAlgebraWeight`). So the
  Chern–Weil formula and its flat case hold for the line `P ×_G ℂ_χ` of every character
  (`integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_eulerClass_characterLine` and
  `evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_characterLine`, in the
  namespace `TauCeti.AssociatedBundle`), for instance the determinant line of a principal
  `U(n)`-bundle.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (the curvature of induced connections), and Vol. II, Chapter XII (Chern–Weil
  theory).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans. Roy.
  Soc. London Ser. A 308 (1983), 523–615 (flat connections and the degree of a bundle over a
  surface).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped ContDiff InnerProductSpace Manifold Topology Real

namespace TauCeti

namespace AssociatedBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Plane

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {L : EG →L[ℝ] ℝ}

section Curvature

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
  {J₀ : F →L[ℝ] F} (hJ₀ : ∀ (g : G) v, J₀ (g • v) = g • J₀ v)

/-- **The curvature of the induced connection is the central curvature times `J`.** If the
infinitesimal action of `G` on `F` is `ξ_F = L(ξ) J₀`, then the curvature of the covariant
derivative induced by `A` on `P ×_G F` is `R(a, b) w = c_L(A)(a, b) J w`, where `J` is `J₀` read
on the associated fibres and `c_L(A)` is the image of the curvature of `A` under `L`, descended to
the base. -/
theorem curvatureTensor_covariantDerivative_eq_smul
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)
    (hLJ : ∀ (ξ : EG) (v : F), fundamentalLinearMap IG G F ξ v = L ξ • J₀ v)
    (x : B) (a b : TangentSpace IB x) (w : AssociatedBundle G P F x) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    (covariantDerivative (F := F) A).curvatureTensor x a b w =
      (hA.curvaturePairing hβ hL).val x ![a, b] • continuousLinearMap (P := P) J₀ hJ₀ x w := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have : ContMDiffSMul IG 𝓘(ℝ, F) (minSmoothness ℝ 2) G F :=
    ContMDiffSMul.of_le (by rw [minSmoothness_of_isRCLikeNormedField])
  -- Evaluate the curvature operator on smooth fields and a smooth section through `a`, `b`, `w`.
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ a
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ b
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB F ∞ w
  rw [CovariantDerivative.curvatureTensor_apply _ x hX hY hσ]
  -- Read `σ` in the preferred frame of `P` at `x`.
  have hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P
      ⟨y, (trivializationAt G P x).symm y 1⟩) x :=
    PrincipalBundle.preferredSection_def (G := G) (P := P) x ▸
      PrincipalBundle.contMDiffAt_preferredSection (IB := IB) (IG := IG) x
  have hu : ContMDiffAt IB 𝓘(ℝ, F) 2
      (fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2) x :=
    ((contMDiffAt_section_iff x).1 (hσ x)).of_le ENat.LEInfty.out
  have hσ' := eventually_eq_mk_symm_one_trivializationAt_snd
    (mem_baseSet_trivializationAt G P x) σ
  rw [curvatureOperator_covariantDerivative_of_eventuallyEq_mk β hβ hA hs hu
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)) hσ',
    hLJ, mk_smul_scalar]
  conv_rhs => rw [hσ'.self_of_nhds, continuousLinearMap_mk]
  congr 1
  -- The scalar is `L` applied to the curvature of `A` on the lifts of `X x` and `Y x` along the
  -- preferred section, which the projection carries back to `X x` and `Y x`.
  have hpt : ∀ (y : B), y = x → ∀ v : Fin 2 → EB,
      (hA.curvaturePairing hβ hL).val y v = (hA.curvaturePairing hβ hL).val x v := by
    rintro _ rfl v
    rfl
  rw [mpullback_apply_pair,
    ← PrincipalBundle.IsConnectionForm.curvaturePairing_apply_mfderiv (hβ := hβ) (hL := hL) hA]
  refine (hpt _ (ManifoldTotalSpace.proj_homeomorph G x _) _).trans ?_
  congr 1
  funext i
  fin_cases i <;> simpa using
    ManifoldTotalSpace.mfderiv_proj_mfderiv_homeomorph_mk (hs.mdifferentiableAt (by simp)) _

end Curvature

section HermitianLine

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F] [IsIsometricSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
  {J₀ : F →L[ℝ] F} (hJ₀ : ∀ (g : G) v, J₀ (g • v) = g • J₀ v)

omit [IB.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F] in
/-- **The induced connection on an associated Hermitian plane bundle is unitary.** If `G` acts
isometrically on a real inner product plane `F`, commuting with a skew-adjoint complex structure
`J₀`, then the covariant derivative induced by a connection form `A` on `P ×_G F`, with the complex
structure `J` read from `J₀` on the associated fibres, is a Hermitian line. -/
theorem isHermitianLine_covariantDerivative (hF : finrank ℝ F = 2)
    (hskew : ∀ a b : F, ⟪J₀ a, b⟫_ℝ = -⟪a, J₀ b⟫_ℝ) (hsq : ∀ a : F, J₀ (J₀ a) = -a)
    (hA : PrincipalBundle.IsConnectionForm A) :
    (covariantDerivative (F := F) A).IsHermitianLine (continuousLinearMap (P := P) J₀ hJ₀) := by
  have : ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB :=
    ContMDiffVectorBundle.of_le ENat.LEInfty.out
  refine (isMetricCompatible_covariantDerivative hA).isHermitianLine hF
    (contMDiff_continuousLinearMap J₀ hJ₀) (fun x a b ↦ ?_) (fun x a ↦ ?_)
  · obtain ⟨p, a, rfl⟩ := exists_mk a
    obtain ⟨b, rfl⟩ := (mkContinuousLinearEquiv ℝ G (F := F) p).surjective b
    rw [mkContinuousLinearEquiv_apply, continuousLinearMap_mk, continuousLinearMap_mk, inner_mk,
      inner_mk, hskew]
  · obtain ⟨p, a, rfl⟩ := exists_mk a
    rw [continuousLinearMap_mk, continuousLinearMap_mk, hsq, mk_neg]

/-- **The curvature form of the associated Hermitian line is the central curvature form.** If the
infinitesimal action of `G` on the plane `F` is `ξ_F = L(ξ) J₀`, then the real curvature form `f`
of the Hermitian line `(P ×_G F, J, ∇)`, defined by `R = f J`, is the image `c_L(A)` of the
curvature of `A` under `L`, descended to the base. -/
theorem lineCurvatureForm_covariantDerivative (hF : finrank ℝ F = 2)
    (hskew : ∀ a b : F, ⟪J₀ a, b⟫_ℝ = -⟪a, J₀ b⟫_ℝ) (hsq : ∀ a : F, J₀ (J₀ a) = -a)
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (hLJ : ∀ (ξ : EG) (v : F), fundamentalLinearMap IG G F ξ v = L ξ • J₀ v) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    haveI : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
    (covariantDerivative (F := F) A).lineCurvatureForm (continuousLinearMap (P := P) J₀ hJ₀) =
      (hA.curvaturePairing hβ
        (apply_adjointContinuousLinearMap_eq_of_fundamentalLinearMap_eq_smul hJ₀ hsq hLJ)).val := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  funext x
  ext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact (isHermitianLine_covariantDerivative hJ₀ hF hskew hsq hA).lineCurvatureForm_apply_eq
    (curvatureTensor_covariantDerivative_eq_smul hJ₀ hβ hA _ hLJ x _ _)

end HermitianLine

end Plane

section SurfaceIntegral

variable {B G F : Type} {P : B → Type}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {L : EG →L[ℝ] ℝ}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F] [IsIsometricSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
  {J₀ : F →L[ℝ] F} (hJ₀ : ∀ (g : G) v, J₀ (g • v) = g • J₀ v)
  {X N : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N] [CompactSpace N]

open CovariantDerivative.IsHermitianLine in
/-- **Rank-one Chern–Weil for a principal bundle, on closed surfaces.** Let `G` act isometrically
on a real inner product plane `F`, commuting with a skew-adjoint complex structure `J₀`, with
infinitesimal action `ξ_F = L(ξ) J₀`, and orient `V = P ×_G F` as a complex line by the frames
`(v, J v)`. For a connection form `A` on `P` and a smooth map `g : N → B` from a closed surface
oriented by `oN`, the central curvature form `c_L(A)` satisfies

`∫_N g^* c_L(A) = -2π ⟨e(V), g_*[N]⟩`,

where `e(V)` is the Euler class of `V`, the first Chern class of the complex line `(V, J)`. -/
theorem integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
    (hF : finrank ℝ F = 2)
    (hskew : ∀ a b : F, ⟪J₀ a, b⟫_ℝ = -⟪a, J₀ b⟫_ℝ) (hsq : ∀ a : F, J₀ (J₀ a) = -a)
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (hLJ : ∀ (ξ : EG) (v : F), fundamentalLinearMap IG G F ξ v = L ξ • J₀ v)
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (o : VectorBundleOrientation F (AssociatedBundle G P F) (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle G P F x),
      b.toBasis.orientation = o x ∧ continuousLinearMap (P := P) J₀ hJ₀ x (b 0) = b 1)
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    haveI : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
    integralTopForm oN (mpullback 𝓘(ℝ, X) IB g (hA.curvaturePairing hβ
        (apply_adjointContinuousLinearMap_eq_of_fundamentalLinearMap_eq_smul hJ₀ hsq hLJ)).val) =
      -(2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g) (o.eulerClass hF)).down) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  rw [← lineCurvatureForm_covariantDerivative hJ₀ hF hskew hsq hβ hA hLJ]
  exact
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
      hX oN (isHermitianLine_covariantDerivative hJ₀ hF hskew hsq hA) o hJo g

/-- **A plane bundle associated to a flat bundle has Euler number zero on every closed surface.**
Under the hypotheses of
`TauCeti.AssociatedBundle.`
`integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`,
if the connection form `A` is flat, `F_A = 0`, then `⟨e(V), g_*[N]⟩ = 0` for every smooth map `g`
from a closed oriented surface. In particular, over a closed oriented surface `B`, with `g` the
identity: if `V` has nonzero degree `⟨e(V), [B]⟩`, then `P` admits no flat connection. -/
theorem evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero (hF : finrank ℝ F = 2)
    (hskew : ∀ a b : F, ⟪J₀ a, b⟫_ℝ = -⟪a, J₀ b⟫_ℝ) (hsq : ∀ a : F, J₀ (J₀ a) = -a)
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (hflat : gaugeCurvature β A = 0)
    (hLJ : ∀ (ξ : EG) (v : F), fundamentalLinearMap IG G F ξ v = L ξ • J₀ v)
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (o : VectorBundleOrientation F (AssociatedBundle G P F) (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle G P F x),
      b.toBasis.orientation = o x ∧ continuousLinearMap (P := P) J₀ hJ₀ x (b 0) = b 1)
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    (oN.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.ofClass g) (o.eulerClass hF) = 0 := by
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  have h :=
    integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
    hJ₀ hF hskew hsq hβ hA hLJ hX oN o hJo g
  rw [PrincipalBundle.IsConnectionForm.curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero hA hflat,
    ZeroMemClass.coe_zero, map_zero, integralTopForm_zero, eq_comm, neg_eq_zero, mul_eq_zero] at h
  refine ULift.ext ?_
  exact_mod_cast h.resolve_left (by positivity)

end SurfaceIntegral

section Circle

variable {B : Type} {P : B → Type}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {β : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
  {X N : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N] [CompactSpace N]

/-- **A circle bundle with a flat connection has a line of degree zero on every closed surface.**
Let `P → B` be a smooth principal `U(1)`-bundle and `V = P ×_{U(1)} ℂ` its line, oriented as a
complex line by `o`: each fibre has an orthonormal basis `(e, i e)` positive for `o`. If `P` carries
a flat connection form `A`, then `⟨e(V), g_*[N]⟩ = 0` for every smooth map `g` from a closed
oriented surface `N`. In particular, over a closed oriented surface `B`, with `g` the identity, a
principal circle bundle whose line has nonzero degree carries no flat connection. -/
theorem evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_circle
    (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆)
    (hA : PrincipalBundle.IsConnectionForm A) (hflat : gaugeCurvature β A = 0)
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (o : VectorBundleOrientation ℂ (AssociatedBundle Circle P ℂ) (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle Circle P ℂ x),
      b.toBasis.orientation = o x ∧ b 1 = Complex.I • b 0)
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    (oN.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.ofClass g) (o.eulerClass Complex.finrank_real_complex) = 0 := by
  have : ContMDiffVectorBundle ∞ ℂ (AssociatedBundle Circle P ℂ) IB := contMDiffVectorBundle (𝓡 1)
  have hJ₀ : ∀ (z : Circle) (w : ℂ), ContinuousLinearMap.lsmul ℝ ℂ Complex.I (z • w) =
      z • ContinuousLinearMap.lsmul ℝ ℂ Complex.I w := fun z w ↦ by
    simp only [ContinuousLinearMap.lsmul_apply, smul_comm Complex.I z w]
  have hJ : ∀ x (v : AssociatedBundle Circle P ℂ x),
      continuousLinearMap (P := P) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) hJ₀ x v =
        Complex.I • v := fun x v ↦ by
    obtain ⟨p, v, rfl⟩ := exists_mk v
    rw [continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply, mk_smul_scalar]
  -- The circle acts on `ℂ` by multiplication: `J₀ = i`, and `ξ_ℂ = Im (ι_* ξ) i` for the
  -- inclusion `ι : U(1) → ℂ` (`TauCeti.mvfderiv_coe_circle_eq_smul_I`).
  refine evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero hJ₀
    Complex.finrank_real_complex (fun a b ↦ ?_) (fun a ↦ ?_) hβ hA hflat
    (L := LinearMap.toContinuousLinearMap imCircleLieAlgebra) (fun ξ v ↦ ?_) hX oN o
    (fun x ↦ ?_) g
  · simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      Complex.real_inner_I_mul_left a b
  · simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using Complex.I_mul_I_mul a
  · rw [fundamentalLinearMap_circle_apply (ξ := (ξ : GroupLieAlgebra (𝓡 1) Circle))]
    -- The right side unfolds to `imCircleLieAlgebra ξ • (i • v)`, by the definitions of
    -- `LinearMap.toContinuousLinearMap` and `ContinuousLinearMap.lsmul`.
    exact (congrArg (· • v) (mvfderiv_coe_circle_eq_smul_I _)).trans (smul_assoc _ _ _)
  · obtain ⟨b, hb, hb'⟩ := hJo x
    exact ⟨b, hb, by rw [hJ, hb']⟩

end Circle

section Character

variable {B G : Type} {P : B → Type}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {χ : G →ₜ* Circle}
  {X N : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N] [CompactSpace N]

/-- **Rank-one Chern–Weil for the line of a character.** Let `χ : G → U(1)` be a continuous
character and `V = P ×_G ℂ_χ` its line (`TauCeti.CharacterLine`), oriented as a complex line by
`o`: each fibre has an orthonormal basis `(e, i e)` positive for `o`. For a connection form `A` on
`P` and a smooth map `g : N → B` from a closed surface oriented by `oN`, the central curvature form
`c_χ(A)` of the real weight `ξ ↦ Im (ι_* (dχ ξ))` of `χ` satisfies

`∫_N g^* c_χ(A) = -2π ⟨e(V), g_*[N]⟩`. -/
theorem integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_eulerClass_characterLine
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (o : VectorBundleOrientation (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ)) (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle G P (CharacterLine χ) x),
      b.toBasis.orientation = o x ∧ b 1 = Complex.I • b 0)
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    integralTopForm oN (mpullback 𝓘(ℝ, X) IB g (hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val) =
      -(2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)
        (o.eulerClass (CharacterLine.finrank_real_eq_two χ))).down) := by
  have : ContMDiffVectorBundle ∞ (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ)) IB :=
    contMDiffVectorBundle IG
  have hJ₀ : ∀ (g : G) (w : CharacterLine χ), ContinuousLinearMap.lsmul ℝ ℂ Complex.I (g • w) =
      g • ContinuousLinearMap.lsmul ℝ ℂ Complex.I w := fun g w ↦ (smul_comm g Complex.I w).symm
  refine
    integralTopForm_mpullback_curvaturePairing_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass hJ₀
    (CharacterLine.finrank_real_eq_two χ) CharacterLine.real_inner_I_smul_left
    (fun a ↦ by simp [smul_smul])
    hβ hA (fun ξ w ↦ CharacterLine.fundamentalLinearMap_apply ξ w) hX oN o (fun x ↦ ?_) g
  -- The model `J₀ = i` descends to multiplication by `i` on each fibre.
  obtain ⟨b, hb, hb'⟩ := hJo x
  obtain ⟨p, v, hv⟩ := exists_mk (b 0)
  exact ⟨b, hb, by rw [hb', ← hv, continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply,
    mk_smul_scalar]⟩

/-- **The line of a character of a flat bundle has degree zero on every closed surface.** Let
`χ : G → U(1)` be a continuous character and `V = P ×_G ℂ_χ` its line, oriented as a complex line
by `o`. If `P` carries a flat connection form `A`, then `⟨e(V), g_*[N]⟩ = 0` for every smooth map
`g` from a closed oriented surface `N`. In particular, over a closed oriented surface `B`, with `g`
the identity, a principal `G`-bundle for which the line of some character has nonzero degree
carries no flat connection. -/
theorem evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero_characterLine
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (hflat : gaugeCurvature β A = 0) (hX : finrank ℝ X = 2)
    (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (o : VectorBundleOrientation (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ)) (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle G P (CharacterLine χ) x),
      b.toBasis.orientation = o x ∧ b 1 = Complex.I • b 0)
    (g : C^∞⟮𝓘(ℝ, X), N; IB, B⟯) :
    (oN.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.ofClass g) (o.eulerClass (CharacterLine.finrank_real_eq_two χ)) = 0 := by
  have : ContMDiffVectorBundle ∞ (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ)) IB :=
    contMDiffVectorBundle IG
  have hJ₀ : ∀ (g : G) (w : CharacterLine χ), ContinuousLinearMap.lsmul ℝ ℂ Complex.I (g • w) =
      g • ContinuousLinearMap.lsmul ℝ ℂ Complex.I w := fun g w ↦ (smul_comm g Complex.I w).symm
  refine evalFundamentalClass_eulerClass_eq_zero_of_gaugeCurvature_eq_zero hJ₀
    (CharacterLine.finrank_real_eq_two χ) CharacterLine.real_inner_I_smul_left
    (fun a ↦ by simp [smul_smul])
    hβ hA hflat (fun ξ w ↦ CharacterLine.fundamentalLinearMap_apply ξ w) hX oN o (fun x ↦ ?_) g
  -- The model `J₀ = i` descends to multiplication by `i` on each fibre.
  obtain ⟨b, hb, hb'⟩ := hJo x
  obtain ⟨p, v, hv⟩ := exists_mk (b 0)
  exact ⟨b, hb, by rw [hb', ← hv, continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply,
    mk_smul_scalar]⟩

end Character

end AssociatedBundle

end TauCeti
