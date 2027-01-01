/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Rational.Analytic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Evaluation
import TauCeti.Geometry.Manifold.DerivationBundle
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Analytic
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Analytic and algebraic differentials of rational representations

For a rational representation of the complex general linear group, differentiation of its
holomorphic action at the identity agrees with the algebraic differential obtained from its
coordinate-algebra comodule. The comparison uses the native open-submanifold charts on `GLₙ(ℂ)`.

## Main results

* `TauCeti.IsRationalRep.mvfderiv_dual_apply_one`: the comparison for matrix coefficients,
  without a norm on the representation space.
* `TauCeti.IsRationalRep.exists_forall_eq_and_contDiffAt_and_fderiv_eq`: a matrix coefficient is the
  restriction of a function on the matrices that is analytic at invertible matrices, with derivative
  at `1` the matrix coefficient of the algebraic differential.
* `TauCeti.IsRationalRep.apply_differential_eq_of_hasDerivAt`: the algebraic differential computed
  from a matrix coefficient along the curve `1 + cX`.
* `TauCeti.IsRationalRep.mvfderiv_apply_one`: the comparison for the orbit of each vector.
* `TauCeti.IsRationalRep.mvfderiv_toContinuousLinearMap_one`: the operator-valued comparison.
* `TauCeti.IsRationalRep.exists_linearEquiv_mvfderiv_glIrreducible`: the actual analytic
  differential intertwines with the action on the named highest-weight module.

## References

* `TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential`, for the rational
  highest-weight classification used in the analytic intertwining statement.

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  §3.5, Theorem 3.28: the induced Lie algebra map is the derivative at the identity.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter III, §8, Propositions (8.6)–(8.7), pp.154–155, for holomorphic representations of the
  classical complexifications.
-/

public section

open scoped ContDiff Derivation Manifold Matrix.Norms.Operator
open Matrix Manifold WithConv
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

namespace TauCeti.GeneralLinear

variable {n : ℕ}

local notation "O" => coordinateHopfAlgebra ℂ n
local notation "I" => 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ)

private def coordinateValue (f : O) (g : GL (Fin n) ℂ) : ℂ :=
  (generalLinearToPoint n g).ofConv f

private theorem smooth_coordinateValue (f : O) : ContMDiff I 𝓘(ℂ) ω (coordinateValue f) :=
  TauCeti.Matrix.GeneralLinearGroup.contMDiff_of_mem_rationalFunctions
    (mem_rationalFunctions_iff_exists_generalLinearToPoint_apply_eq.mpr ⟨f, fun _ => rfl⟩)

private theorem coordinateValue_one (f : O) :
    coordinateValue f (1 : GL (Fin n) ℂ) = Coalgebra.counit (R := ℂ) f := by
  simp only [coordinateValue, generalLinearToPoint_one, AlgHom.convOne_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Evaluation of regular functions as smooth functions pointed at the identity. -/
private def coordinateValueHom : O →ₐ[ℂ] C^∞⟮I, GL (Fin n) ℂ; ℂ⟯⟨1⟩ where
  toFun f := (⟨coordinateValue f, (smooth_coordinateValue f).of_le (by simp)⟩ :
    C^∞⟮I, GL (Fin n) ℂ; ℂ⟯)
  map_add' f h := DFunLike.ext _ _ fun g ↦ map_add (generalLinearToPoint n g).ofConv f h
  map_zero' := DFunLike.ext _ _ fun g ↦ map_zero (generalLinearToPoint n g).ofConv
  map_mul' f h := DFunLike.ext _ _ fun g ↦ map_mul (generalLinearToPoint n g).ofConv f h
  map_one' := DFunLike.ext _ _ fun g ↦ map_one (generalLinearToPoint n g).ofConv
  commutes' c := DFunLike.ext _ _ fun g ↦ (generalLinearToPoint n g).ofConv.commutes c

private theorem coe_coordinateValueHom (f : O) :
    ⇑(coordinateValueHom f) = coordinateValue f := rfl

private def analyticTangent (v : TangentSpace I (1 : GL (Fin n) ℂ)) :
    Derivation ℂ O (Bialgebra.CounitAlgebra ℂ O ℂ) :=
  coordinateValueHom.tangentAtCounit (LinearMap.id (R := ℂ) (M := ℂ)) (by
    intro f c
    rw [LinearMap.id_apply, LinearMap.id_apply, PointedContMDiffMap.smul_def,
      coe_coordinateValueHom, coordinateValue_one, smul_eq_mul]) (tangentToPointDerivation 1 v)

private theorem analyticTangent_apply (v : TangentSpace I (1 : GL (Fin n) ℂ)) (f : O) :
    Bialgebra.CounitAlgebra.algEquivSelf ℂ O ℂ (analyticTangent v f) =
      mvfderiv I (coordinateValue f) 1 v := by
  rw [analyticTangent, AlgHom.algEquivSelf_tangentAtCounit_apply, LinearMap.id_apply]
  -- The input of the point derivation uses the pointed smooth-map type synonym.
  exact tangentToPointDerivation_apply 1 v (coordinateValueHom f)

private theorem tangentMatrix_analyticTangent (v : TangentSpace I (1 : GL (Fin n) ℂ)) :
    tangentMatrix n (analyticTangent v) =
      mvfderiv I (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ)) 1 v := by
  ext i j
  rw [tangentMatrix_apply, analyticTangent_apply]
  have he : coordinateValue (coordinateHopfAlgebraAlgEquiv ℂ n
      (coordinateRingMap ℂ n (MvPolynomial.X (i, j)))) =
      (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j) :=
    funext fun g => generalLinearToPoint_apply n g i j
  rw [he]
  let e := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact e.mvfderiv_comp_apply
    ((Units.contMDiff_val (𝕜 := ℂ) (R := Matrix (Fin n) (Fin n) ℂ) (n := ω)).mdifferentiable
      (by simp) 1) v

private theorem analyticTangent_eq (v : TangentSpace I (1 : GL (Fin n) ℂ)) :
    analyticTangent v = (tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).symm v := by
  have hv : mvfderiv I (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ)) 1 v = v := by
    rw [Units.mvfderiv_val]
    exact ContinuousLinearMap.id_apply v
  have h := (tangentMatrix_analyticTangent v).trans hv
  rw [← tangentLieEquivMatrix_apply] at h
  exact (tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).toLinearEquiv.eq_symm_apply.mpr h

end TauCeti.GeneralLinear

namespace TauCeti.IsRationalRep

open GeneralLinear

variable {n : ℕ}

local notation "O" => coordinateHopfAlgebra ℂ n
local notation "I" => 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- The derivative of each matrix coefficient at the identity is the coefficient of the
algebraic differential. No norm on the representation space is required. -/
theorem mvfderiv_dual_apply_one (hρ : IsRationalRep ρ) (φ : Module.Dual ℂ W) (w : W)
    (v : TangentSpace I (1 : GL (Fin n) ℂ)) :
    mvfderiv I (fun g : GL (Fin n) ℂ => φ (ρ g w)) 1 v =
      φ (hρ.differential v w) := by
  let _ := hρ.comodule
  have hc : coordinateValue (Comodule.matrixCoefficient (R := ℂ) (C := O) φ w) =
      (fun g : GL (Fin n) ℂ => φ (ρ g w)) := by
    funext g
    rw [coordinateValue, Comodule.apply_matrixCoefficient,
      hρ.basePointsRepresentation_comodule]
  calc
    _ = Bialgebra.CounitAlgebra.algEquivSelf ℂ O ℂ
        (analyticTangent v (Comodule.matrixCoefficient (R := ℂ) (C := O) φ w)) := by
      rw [analyticTangent_apply, hc]
    _ = φ (Comodule.differential (R := ℂ) (H := O) (M := W) (analyticTangent v) w) :=
      Derivation.apply_matrixCoefficient _ φ w
    _ = _ := by
      rw [analyticTangent_eq]
      exact congrArg (fun L : Module.End ℂ W => φ (L w))
        (hρ.differential_apply (v : Matrix (Fin n) (Fin n) ℂ)).symm

/-- A matrix coefficient `g ↦ φ (ρ g w)` of a rational representation is the restriction of a
function on the space of matrices that is analytic at every invertible matrix, and whose derivative
at `1` is `X ↦ φ (dρ X w)`. -/
theorem exists_forall_eq_and_contDiffAt_and_fderiv_eq (hρ : IsRationalRep ρ) (φ : Module.Dual ℂ W)
    (w : W) :
    ∃ F : Matrix (Fin n) (Fin n) ℂ → ℂ, (∀ g : GL (Fin n) ℂ, F g = φ (ρ g w)) ∧
      (∀ g : GL (Fin n) ℂ, ContDiffAt ℂ ω F g) ∧
      ∀ X, fderiv ℂ F 1 X = φ (hρ.differential X w) := by
  have he : Topology.IsOpenEmbedding (Units.val : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
    Units.isOpenEmbedding_val
  let F : Matrix (Fin n) (Fin n) ℂ → ℂ := fun A ↦
    φ (ρ ((he.toOpenPartialHomeomorph Units.val).symm A) w)
  have hF (g : GL (Fin n) ℂ) : F g = φ (ρ g w) := by
    simp only [F]
    rw [he.toOpenPartialHomeomorph_left_inv]
  have hFd (g : GL (Fin n) ℂ) : ContDiffAt ℂ ω F g :=
    (contMDiffOn_iff_contDiffOn.1 ((hρ.contMDiff_dual_apply φ w).comp_contMDiffOn
      (contMDiffOn_isOpenEmbedding_symm he))).contDiffAt (he.isOpen_range.mem_nhds ⟨g, rfl⟩)
  refine ⟨F, hF, hFd, fun X ↦ ?_⟩
  have h1 : HasFDerivAt F (fderiv ℂ F 1) ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
    ((hFd 1).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.hasMFDerivAt.comp (1 : GL (Fin n) ℂ) (Units.hasMFDerivAt_val 1)
  have hcomp : F ∘ Units.val = fun g : GL (Fin n) ℂ ↦ φ (ρ g w) := funext hF
  rw [hcomp] at h2
  rw [← hρ.mvfderiv_dual_apply_one φ w X]
  exact (DFunLike.congr_fun h2.mfderiv X).symm

/-- **The algebraic differential from a curve**: if the matrix coefficient `g ↦ φ (ρ g w)` at the
invertible matrices of the form `1 + cX` is a function `f` of `c` with derivative `a` at `0`, then
`φ (dρ(X) w) = a`. -/
theorem apply_differential_eq_of_hasDerivAt (hρ : IsRationalRep ρ) (φ : Module.Dual ℂ W) (w : W)
    {X : Matrix (Fin n) (Fin n) ℂ} {f : ℂ → ℂ} {a : ℂ}
    (hf : ∀ (c : ℂ) (g : GL (Fin n) ℂ),
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 + c • X → φ (ρ g w) = f c)
    (ha : HasDerivAt f a 0) : φ (hρ.differential X w) = a := by
  obtain ⟨F, hF, hFd, hF1⟩ := hρ.exists_forall_eq_and_contDiffAt_and_fderiv_eq φ w
  have hcurve : HasDerivAt (fun c : ℂ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) + c • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const X).const_add 1
  have hF0 : HasFDerivAt F (fderiv ℂ F 1) ((1 : Matrix (Fin n) (Fin n) ℂ) + (0 : ℂ) • X) := by
    rw [zero_smul, add_zero]
    exact ((hFd 1).differentiableAt (by simp)).hasFDerivAt
  rw [← hF1]
  refine (hF0.comp_hasDerivAt (0 : ℂ) hcurve).unique (ha.congr_of_eventuallyEq ?_)
  -- The matrices `1 + cX` are invertible for small `c`.
  have hunit : ∀ᶠ c in nhds (0 : ℂ), IsUnit ((1 : Matrix (Fin n) (Fin n) ℂ) + c • X) :=
    hcurve.continuousAt.eventually (Units.isOpen.mem_nhds (by simp))
  filter_upwards [hunit] with c hc
  rw [Function.comp_apply, ← hc.unit_spec, hF, hf c hc.unit hc.unit_spec]

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {σ : Representation ℂ (GL (Fin n) ℂ) V}

/-- The derivative at the identity of the orbit of a vector agrees with the algebraic
differential of the rational representation. -/
theorem mvfderiv_apply_one (hσ : IsRationalRep σ) (w : V)
    (v : TangentSpace I (1 : GL (Fin n) ℂ)) :
    mvfderiv I (fun g : GL (Fin n) ℂ => σ g w) 1 v =
      hσ.differential v w := by
  let _ : FiniteDimensional ℂ V := hσ.finite
  have hact : MDifferentiableAt I 𝓘(ℂ, V) (fun g : GL (Fin n) ℂ => σ g w) 1 := by
    have ha := (ContinuousLinearMap.apply ℂ V w).contDiff.contMDiff.comp
      hσ.contMDiff_toContinuousLinearMap
    exact (ha.congr (fun g => Module.End.toContinuousLinearMap_apply _ _)).mdifferentiable
      (by simp) 1
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro φ
  calc
    _ = mvfderiv I (fun g : GL (Fin n) ℂ => φ (σ g w)) 1 v :=
      (φ.mvfderiv_comp_apply hact v).symm
    _ = _ := mvfderiv_dual_apply_one hσ φ.toLinearMap w v

/-- The operator-valued manifold derivative at the identity is the algebraic differential,
viewed as a continuous operator. -/
theorem mvfderiv_toContinuousLinearMap_one (hσ : IsRationalRep σ)
    (v : TangentSpace I (1 : GL (Fin n) ℂ)) :
    let _ : FiniteDimensional ℂ V := hσ.finite
    mvfderiv I (fun g : GL (Fin n) ℂ => Module.End.toContinuousLinearMap V (σ g)) 1 v =
      Module.End.toContinuousLinearMap V (hσ.differential v) := by
  let _ : FiniteDimensional ℂ V := hσ.finite
  ext w
  calc
    _ = mvfderiv I (fun g : GL (Fin n) ℂ => σ g w) 1 v := by
      have he := (ContinuousLinearMap.apply ℂ V w).mvfderiv_comp_apply
        (hσ.contMDiff_toContinuousLinearMap.mdifferentiable (by simp) 1) v
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
        Module.End.toContinuousLinearMap_apply] using he.symm
    _ = _ := by rw [mvfderiv_apply_one hσ, Module.End.toContinuousLinearMap_apply]


/-- An irreducible rational representation with highest weight `λ` has a linear equivalence
with the named highest-weight module that intertwines the manifold derivative of its action. -/
theorem exists_linearEquiv_mvfderiv_glIrreducible (hσ : IsRationalRep σ)
    [σ.IsIrreducible] {l : DominantWeight n} {w : V} (hw0 : w ≠ 0)
    (hwl : w ∈ weightSpace σ l.val)
    (hw : ∀ (i j : Fin n) (hij : i < j) (c : ℂ), σ (transvectionUnit hij.ne c) w = w) :
    ∃ e : V ≃ₗ[ℂ] glIrreducible n (fun i ↦ (l.val i : ℂ)),
      ∀ (X : Matrix (Fin n) (Fin n) ℂ) (v : V),
        e (mvfderiv 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ)
          (fun g : GL (Fin n) ℂ => σ g v) 1 X) = ⁅X, e v⁆ := by
  let _ := LieRingModule.compLieHom V hσ.differential
  obtain ⟨e⟩ := hσ.nonempty_lieModuleEquiv_glIrreducible hw0 hwl hw
  refine ⟨e.toLinearEquiv, fun X v => ?_⟩
  calc
    _ = e (hσ.differential X v) := congrArg e (hσ.mvfderiv_apply_one v X)
    _ = _ := e.map_lie X v

end Normed

end TauCeti.IsRationalRep
