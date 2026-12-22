/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Rough connection potentials and their weak curvature

Let `S` be a compact matrix structure group with Lie algebra `𝔤` (`S.NormedLieAlgebra`), let `E` be
a real inner product space of finite dimension `d`, and let `Ω ⊆ E` be open. A connection on the
trivial bundle over `Ω` is given by its potential, a `𝔤`-valued one-form `A : E → E →L[ℝ] 𝔤`. This
file sets up the potentials of the critical Sobolev class `W^{1,d/2}_loc(Ω; 𝔤 ⊗ E*)` and their
curvature

`F = dA + ½[A ∧ A]`, that is `F_{vw} = ∂ᵥA_w - ∂_wA_v + [A_v, A_w]`,

formed with a weak derivative of `A`.

* `S.IsRoughPotential Ω A` says that `A` is of class `W^{1,d/2}_loc` on `Ω`: the global potentials
  among the rough connections `A^{1,d/2}_loc(Ω)` of Oh and Tataru.
* `S.HasCurvatureOn Ω A F` says that `F` is the curvature of `A` on `Ω` for some weak derivative of
  `A`. Like the weak derivative, the curvature is determined almost everywhere on `Ω`
  (`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.ae_eq`).

A rough potential has a curvature, which is locally `L^{d/2}`
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.memLpLoc`): the derivative terms are, by
definition, and the bracket `[A, A]` is because `W^{1,d/2}_loc ⊆ L^d_loc`. For a `C¹` potential the
curvature is the classical one: as a matrix it is `TauCeti.connectionCurvature` of the
matrix-valued one-form underlying `A`
(`TauCeti.CompactMatrixStructureGroup.hasCurvatureOn_of_contDiffOn`,
`TauCeti.CompactMatrixStructureGroup.connectionCurvature_eq_coe_curvatureOfFDeriv`).

The dilation `A_c(x) = c A(c x)` has curvature `c² F(c x)`, a translate of `A` has the translated
curvature, and the constant gauge transformation `g` acts by `F[Ad(g) A] = Ad(g) F[A]`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.curvatureOfFDeriv`: the curvature as a function of the
  value and the derivative of the potential at a point.
* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn`: the weak curvature.
* `TauCeti.CompactMatrixStructureGroup.IsRoughPotential`: potentials of class `W^{1,d/2}_loc`.
* `TauCeti.CompactMatrixStructureGroup.IsRoughPotential.exists_hasCurvatureOn`,
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.memLpLoc`: the curvature exists, and lies
  in `L^{d/2}_loc`.
* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.dilate`,
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.comp_add_right`,
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.ad`: dilations, translations and constant
  gauge transformations.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Operator

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E]

/-! ### The bracket -/

/-- The Lie bracket of the Lie algebra of a structure group, as a continuous bilinear map. -/
def lieBracketL : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (LieModule.toEnd ℝ S.NormedLieAlgebra S.NormedLieAlgebra).toLinearMap)

@[simp]
theorem lieBracketL_apply (X Y : S.NormedLieAlgebra) : S.lieBracketL X Y = ⁅X, Y⁆ := by
  simp [lieBracketL]

/-! ### Curvature at a point -/

variable [InnerProductSpace ℝ E]

/-- The **curvature** `F_{vw} = ∂ᵥA_w - ∂_wA_v + [A_v, A_w]` as a function of the value `a` of the
potential and its derivative `D` at a point: `F_{vw} = D v w - D w v + [a v, a w]`. -/
def curvatureOfFDeriv (a : E →L[ℝ] S.NormedLieAlgebra) (D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
  D - D.flip + S.lieBracketL.bilinearComp a a

variable {a : E →L[ℝ] S.NormedLieAlgebra} {D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

@[simp]
theorem curvatureOfFDeriv_apply (v w : E) :
    S.curvatureOfFDeriv a D v w = D v w - D w v + ⁅a v, a w⁆ := by
  simp [curvatureOfFDeriv]

theorem curvatureOfFDeriv_apply_self (v : E) : S.curvatureOfFDeriv a D v v = 0 := by simp

/-- The curvature is antisymmetric. -/
theorem curvatureOfFDeriv_apply_swap (v w : E) :
    S.curvatureOfFDeriv a D w v = -S.curvatureOfFDeriv a D v w := by
  rw [curvatureOfFDeriv_apply, curvatureOfFDeriv_apply, ← lie_skew (a v) (a w)]
  abel

section Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Agreement with the classical curvature.** At a point where the potential `A` is
differentiable, the curvature of `A`, read in the matrices, is `TauCeti.connectionCurvature` of the
matrix-valued one-form `A'` underlying `A`. -/
theorem connectionCurvature_eq_coe_curvatureOfFDeriv {A : E → E →L[ℝ] S.NormedLieAlgebra}
    {A' : E → E →L[ℝ] Matrix n n ℂ} (hAA' : ∀ y v, A' y v = (A y v : Matrix n n ℂ)) {x : E}
    (hA : DifferentiableAt ℝ A x) (v w : E) :
    connectionCurvature ℝ A' x v w =
      (S.curvatureOfFDeriv (A x) (fderiv ℝ A x) v w : Matrix n n ℂ) := by
  let T : S.NormedLieAlgebra →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    (S.group.matrixLieAlgebra.toSubmodule.subtype ∘ₗ
      S.lieEquivMatrixLieAlgebra.toLinearEquiv.toLinearMap)
  have hT (X : S.NormedLieAlgebra) : T X = (X : Matrix n n ℂ) := by simp [T]
  let L := ContinuousLinearMap.compL ℝ E S.NormedLieAlgebra (Matrix n n ℂ) T
  have hA' : A' = fun y => L (A y) := funext fun y => ContinuousLinearMap.ext fun v =>
    (hAA' y v).trans (hT _).symm
  have hd : fderiv ℝ A' x = L ∘L fderiv ℝ A x := by
    rw [hA']
    exact (L.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  rw [connectionCurvature_apply, hd, hAA', hAA', curvatureOfFDeriv_apply]
  simp [L, hT]

end Matrix

/-- `Ad(g)` acts on the curvature: the constant gauge transformation `g` sends a potential with
value `a` and derivative `D` to one with curvature `Ad(g) F`. -/
theorem curvatureOfFDeriv_ad (g : S.group) :
    S.curvatureOfFDeriv ((S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L a)
        ((ContinuousLinearMap.compL ℝ E _ _
          (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) ∘L D) =
      (ContinuousLinearMap.compL ℝ E _ _
        (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) ∘L S.curvatureOfFDeriv a D := by
  ext1 v; ext1 w
  simp

/-- Scaling the value by `c` and the derivative by `c²` scales the curvature by `c²`. -/
theorem curvatureOfFDeriv_smul (c : ℝ) :
    S.curvatureOfFDeriv (c • a) (c ^ 2 • D) = c ^ 2 • S.curvatureOfFDeriv a D := by
  ext1 v; ext1 w
  simp [smul_sub, smul_smul, sq]

/-! ### The weak curvature -/

variable [MeasurableSpace E]

/-- `S.HasCurvatureOn Ω A F μ` says that `F` is the **weak curvature** `dA + ½[A ∧ A]` on `Ω` of
the potential `A`: for a weak derivative `D` of `A` on `Ω`,
`F_{vw} = D v w - D w v + [A v, A w]` almost everywhere on `Ω`. -/
def HasCurvatureOn (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (μ : Measure E := by volume_tac) : Prop :=
  ∃ D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra, HasWeakFDerivOn μ Ω A D ∧
    F =ᵐ[μ.restrict Ω] fun x => S.curvatureOfFDeriv (A x) (D x)

variable {S} {μ : Measure E} {Ω Ω' : Opens E} {A A' : E → E →L[ℝ] S.NormedLieAlgebra}
  {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

/-- The constructor-and-eliminator form of `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn`. -/
theorem hasCurvatureOn_iff : S.HasCurvatureOn Ω A F μ ↔
    ∃ D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra, HasWeakFDerivOn μ Ω A D ∧
      F =ᵐ[μ.restrict Ω] fun x => S.curvatureOfFDeriv (A x) (D x) :=
  Iff.rfl

/-- A weak derivative determines a weak curvature. -/
theorem _root_.TauCeti.HasWeakFDerivOn.hasCurvatureOn
    {D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hD : HasWeakFDerivOn μ Ω A D) :
    S.HasCurvatureOn Ω A (fun x => S.curvatureOfFDeriv (A x) (D x)) μ :=
  ⟨D, hD, .rfl⟩

/-- The zero potential has zero curvature. For a finite structure group it is the only potential, by
`TauCeti.CompactMatrixStructureGroup.subsingleton_normedLieAlgebra_of_countable`. -/
theorem hasCurvatureOn_zero : S.HasCurvatureOn Ω 0 0 μ :=
  ⟨0, hasWeakFDerivOn_zero, .of_forall fun x => by ext v w; simp⟩

namespace HasCurvatureOn

/-- The curvature may be changed on a null set. -/
theorem congr_ae_curvature (h : S.HasCurvatureOn Ω A F μ) (hF : F =ᵐ[μ.restrict Ω] F') :
    S.HasCurvatureOn Ω A F' μ :=
  let ⟨D, hD, hFD⟩ := h
  ⟨D, hD, hF.symm.trans hFD⟩

/-- The potential may be changed on a null set. -/
theorem congr_ae (h : S.HasCurvatureOn Ω A F μ) (hA : A =ᵐ[μ.restrict Ω] A') :
    S.HasCurvatureOn Ω A' F μ :=
  let ⟨D, hD, hFD⟩ := h
  ⟨D, hD.congr_ae hA, by filter_upwards [hFD, hA] with x hx hAx; rw [hx, hAx]⟩

/-- The curvature restricts to smaller open sets. -/
theorem mono (h : S.HasCurvatureOn Ω A F μ) (hΩ : Ω' ≤ Ω) : S.HasCurvatureOn Ω' A F μ :=
  let ⟨D, hD, hFD⟩ := h
  ⟨D, hD.mono hΩ, ae_restrict_of_ae_restrict_of_subset hΩ hFD⟩

/-- The weak curvature is antisymmetric. -/
theorem ae_apply_swap (h : S.HasCurvatureOn Ω A F μ) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F x w v = -F x v w :=
  let ⟨_, _, hFD⟩ := h
  hFD.mono fun x hx v w => by rw [hx, curvatureOfFDeriv_apply_swap]

/-- The curvature of `Ad(g) A` is `Ad(g) F`, for a constant gauge transformation `g`. -/
theorem ad [OpensMeasurableSpace E] (h : S.HasCurvatureOn Ω A F μ) (g : S.group) :
    S.HasCurvatureOn Ω
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x)
      (fun x => (ContinuousLinearMap.compL ℝ E _ _
        (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) ∘L F x) μ :=
  let ⟨_, hD, hFD⟩ := h
  ⟨_, hD.clm_comp (ContinuousLinearMap.compL ℝ E _ _
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap),
    hFD.mono fun x hx => by dsimp only; rw [hx, curvatureOfFDeriv_ad]⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **The weak curvature is unique** almost everywhere. -/
theorem ae_eq (h : S.HasCurvatureOn Ω A F μ)
    (h' : S.HasCurvatureOn Ω A F' μ) : F =ᵐ[μ.restrict Ω] F' := by
  obtain ⟨D, hD, hFD⟩ := h
  obtain ⟨D', hD', hFD'⟩ := h'
  filter_upwards [hFD, hFD', hD.ae_eq hD'] with x hx hx' hDx
  rw [hx, hx', hDx]

variable [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- **Translations.** The translate `x ↦ A (x + h)` has curvature `x ↦ F (x + h)`. -/
theorem comp_add_right {b : E} (h : S.HasCurvatureOn Ω A F μ)
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) :
    S.HasCurvatureOn Ω' (fun x => A (x + b)) (fun x => F (x + b)) μ := by
  obtain ⟨D, hD, hFD⟩ := h
  refine ⟨_, hD.comp_add_right hΩ, ?_⟩
  have hq : QuasiMeasurePreserving (· + b) (μ.restrict Ω') (μ.restrict Ω) :=
    ((measurePreserving_add_right μ b).quasiMeasurePreserving).restrict hΩ
  exact hq.ae_eq_comp hFD

/-- **Dilations.** The dilate `A_c(x) = c A(c x)` has curvature `c² F(c x)`. -/
theorem dilate {c : ℝ} (h : S.HasCurvatureOn Ω A F μ)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) :
    S.HasCurvatureOn Ω' (fun x => c • A (c • x)) (fun x => c ^ 2 • F (c • x)) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine (hasCurvatureOn_zero.congr_ae (.of_forall fun x => ?_)).congr_ae_curvature
      (.of_forall fun x => ?_)
    · ext1 v; simp
    · ext1 v; ext1 w; simp
  obtain ⟨D, hD, hFD⟩ := h
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he (x : E) : e x = c • x := by
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  have hD' : HasWeakFDerivOn μ Ω' (fun x => c • A (c • x)) fun x => c ^ 2 • D (c • x) := by
    have h := (hD.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ) (U := Ω') e
      fun x hx => by simpa only [he] using hΩ hx).const_smul c
    convert h using 2 with x
    · simp only [Pi.smul_apply, Function.comp_apply, he]
    · ext v
      simp [he, sq, smul_smul]
  refine ⟨_, hD', ?_⟩
  have hq : QuasiMeasurePreserving (c • · : E → E) (μ.restrict Ω') (μ.restrict Ω) :=
    (Measure.quasiMeasurePreserving_smul μ hc).restrict hΩ
  filter_upwards [hq.ae_eq_comp hFD] with x hx
  rw [curvatureOfFDeriv_smul, show F (c • x) = S.curvatureOfFDeriv (A (c • x)) (D (c • x)) from hx]

end FiniteDimensional

end HasCurvatureOn

/-- **Smooth potentials.** The weak curvature of a potential that is `C¹` on `Ω` is its classical
curvature, which is `TauCeti.connectionCurvature` read in the matrices
(`TauCeti.CompactMatrixStructureGroup.connectionCurvature_eq_coe_curvatureOfFDeriv`). -/
theorem hasCurvatureOn_of_contDiffOn [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (hA : ContDiffOn ℝ 1 A Ω) :
    S.HasCurvatureOn Ω A (fun x => S.curvatureOfFDeriv (A x) (fderiv ℝ A x)) μ :=
  hA.hasWeakFDerivOn_fderiv.hasCurvatureOn

/-! ### Potentials of class `W^{1,d/2}_loc` -/

variable (S) in
/-- `S.IsRoughPotential Ω A μ` says that the one-form `A` with values in the Lie algebra of `S` is
the potential on `Ω` of a **rough connection** on the trivial bundle: `A` is of the critical class
`W^{1,d/2}_loc(Ω)`, where `d` is the dimension of `E`. -/
def IsRoughPotential (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : Prop :=
  MemW1pLoc (finrank ℝ E / 2) Ω A μ

theorem isRoughPotential_iff :
    S.IsRoughPotential Ω A μ ↔ MemW1pLoc (finrank ℝ E / 2) Ω A μ :=
  Iff.rfl

namespace IsRoughPotential

/-- A rough potential has a weak curvature. -/
theorem exists_hasCurvatureOn (hA : S.IsRoughPotential Ω A μ) :
    ∃ F, S.HasCurvatureOn Ω A F μ :=
  let ⟨_, hD, _⟩ := hA.exists_hasWeakFDerivOn
  ⟨_, hD.hasCurvatureOn⟩

/-- Rough potentials restrict to smaller open sets. -/
theorem mono (hA : S.IsRoughPotential Ω A μ) (hΩ : Ω' ≤ Ω) : S.IsRoughPotential Ω' A μ :=
  MemW1pLoc.mono hA hΩ

/-- A rough potential may be changed on a null set. -/
theorem congr_ae (hA : S.IsRoughPotential Ω A μ) (h : A =ᵐ[μ.restrict Ω] A') :
    S.IsRoughPotential Ω A' μ :=
  MemW1pLoc.congr_ae hA h

/-- A constant gauge transformation preserves rough potentials. -/
theorem ad [OpensMeasurableSpace E] (hA : S.IsRoughPotential Ω A μ) (g : S.group) :
    S.IsRoughPotential Ω
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ :=
  MemW1pLoc.clm_comp hA (ContinuousLinearMap.compL ℝ E _ _
    (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap)

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- In dimension `d`, a rough potential is locally `L^d`. -/
theorem memLpLoc_finrank (hA : S.IsRoughPotential Ω A μ) : MemLpLoc (finrank ℝ E) Ω A μ :=
  MemW1pLoc.memLpLoc_finrank hA

/-- The dilate `A_c(x) = c A(c x)` of a rough potential is a rough potential. -/
theorem dilate {c : ℝ} (hA : S.IsRoughPotential Ω A μ)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) :
    S.IsRoughPotential Ω' (fun x => c • A (c • x)) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    exact memW1pLoc_zero
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he (x : E) : e x = c • x := by
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  have hAe : (fun x => c • A (c • x)) = c • (A ∘ e) := funext fun x => by
    rw [Pi.smul_apply, Function.comp_apply, he]
  rw [isRoughPotential_iff, hAe]
  exact (MemW1pLoc.comp_continuousLinearEquiv (μ := μ) (U := Ω') hA e
    fun x hx => by simpa only [he] using hΩ hx).const_smul c

end IsRoughPotential

/-- Potentials that are `C¹` on `Ω` are rough potentials. -/
theorem isRoughPotential_of_contDiffOn [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (hA : ContDiffOn ℝ 1 A Ω) : S.IsRoughPotential Ω A μ :=
  hA.memW1pLoc

section Bilinear

variable {X F G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedAddCommGroup H] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℝ H] {α : Type*} [MeasurableSpace α] {ν : Measure α}

private theorem memLp_of_isBoundedLinearMap {p : ℝ≥0∞} {f : α → F} {T : F → H}
    (hT : IsBoundedLinearMap ℝ T) (hf : MemLp f p ν) : MemLp (fun x => T (f x)) p ν :=
  hT.toContinuousLinearMap.comp_memLp' hf

private theorem memLp_of_isBoundedBilinearMap {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f : α → F} {g : α → G} {B : F × G → H} (hB : IsBoundedBilinearMap ℝ B)
    (hf : MemLp f p ν) (hg : MemLp g q ν) : MemLp (fun x => B (f x, g x)) r ν :=
  hB.toContinuousLinearMap.memLp_of_bilin r hf hg

private theorem isBoundedBilinearMap_bilinearComp (L : F →L[ℝ] F →L[ℝ] F) :
    IsBoundedBilinearMap ℝ fun q : (X →L[ℝ] F) × (X →L[ℝ] F) => L.bilinearComp q.1 q.2 where
  add_left _ _ _ := by ext; simp
  smul_left _ _ _ := by ext; simp
  add_right _ _ _ := by ext; simp
  smul_right _ _ _ := by ext; simp
  bound := by
    refine ⟨‖L‖ + 1, by positivity, fun b c => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
    calc ‖L (b v) (c w)‖ ≤ ‖L‖ * ‖b v‖ * ‖c w‖ := L.le_opNorm₂ _ _
      _ ≤ (‖L‖ + 1) * (‖b‖ * ‖v‖) * (‖c‖ * ‖w‖) := by
        gcongr
        exacts [(lt_add_one _).le, b.le_opNorm v, c.le_opNorm w]
      _ = (‖L‖ + 1) * ‖b‖ * ‖c‖ * ‖v‖ * ‖w‖ := by ring

private theorem isBoundedLinearMap_flip :
    IsBoundedLinearMap ℝ fun T : X →L[ℝ] X →L[ℝ] F => T.flip where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, one_pos, fun T => T.opNorm_flip.le.trans_eq (one_mul _).symm⟩

/-! The type arguments below are explicit because unifying them through the norms on spaces of
continuous linear maps is slow. -/

omit [NormedSpace ℝ G] in
private theorem aestronglyMeasurable_sub_add {f g h : α → G} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (hh : AEStronglyMeasurable h ν) :
    AEStronglyMeasurable (fun x => f x - g x + h x) ν :=
  (hf.sub hg).add hh

omit [NormedSpace ℝ G] in
private theorem memLp_sub_add {p : ℝ≥0∞} {f g h : α → G} (hf : MemLp f p ν) (hg : MemLp g p ν)
    (hh : MemLp h p ν) : MemLp (fun x => f x - g x + h x) p ν :=
  (hf.sub hg).add hh

private theorem aestronglyMeasurable_of_isBoundedLinearMap {f : α → F} {T : F → H}
    (hT : IsBoundedLinearMap ℝ T) (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun x => T (f x)) ν :=
  hT.continuous.comp_aestronglyMeasurable hf

private theorem aestronglyMeasurable_of_isBoundedBilinearMap {f : α → F} {g : α → G}
    {B : F × G → H} (hB : IsBoundedBilinearMap ℝ B) (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) : AEStronglyMeasurable (fun x => B (f x, g x)) ν :=
  hB.continuous.comp_aestronglyMeasurable (hf.prodMk hg)

/-- A field `D - Dᵀ + L (a, a)`, with `D` in `Lʳ` and `a` in `Lᵖ` for `2/p = 1/r`, is in `Lʳ`. -/
private theorem memLp_sub_flip_add_bilinearComp {p r : ℝ≥0∞} [ENNReal.HolderTriple p p r]
    (L : F →L[ℝ] F →L[ℝ] F) {D : α → X →L[ℝ] X →L[ℝ] F} {a : α → X →L[ℝ] F}
    (hD : MemLp D r ν) (ha : MemLp a p ν) :
    MemLp (fun x => D x - (D x).flip + L.bilinearComp (a x) (a x)) r ν :=
  memLp_sub_add (G := X →L[ℝ] X →L[ℝ] F) (g := fun x => (D x).flip)
    (h := fun x => L.bilinearComp (a x) (a x)) hD
    (memLp_of_isBoundedLinearMap (F := X →L[ℝ] X →L[ℝ] F) (H := X →L[ℝ] X →L[ℝ] F)
      (T := fun T => T.flip) (f := D) isBoundedLinearMap_flip hD)
    (memLp_of_isBoundedBilinearMap (F := X →L[ℝ] F) (G := X →L[ℝ] F) (H := X →L[ℝ] X →L[ℝ] F)
      (f := a) (g := a) (B := fun q => L.bilinearComp q.1 q.2)
      (isBoundedBilinearMap_bilinearComp L) ha ha)

/-- The field `D - Dᵀ + L (a, a)` is almost everywhere strongly measurable when `D` and `a` are. -/
private theorem aestronglyMeasurable_sub_flip_add_bilinearComp (L : F →L[ℝ] F →L[ℝ] F)
    {D : α → X →L[ℝ] X →L[ℝ] F} {a : α → X →L[ℝ] F} (hD : AEStronglyMeasurable D ν)
    (ha : AEStronglyMeasurable a ν) :
    AEStronglyMeasurable (fun x => D x - (D x).flip + L.bilinearComp (a x) (a x)) ν :=
  aestronglyMeasurable_sub_add (G := X →L[ℝ] X →L[ℝ] F) (g := fun x => (D x).flip)
    (h := fun x => L.bilinearComp (a x) (a x)) hD
    (aestronglyMeasurable_of_isBoundedLinearMap (F := X →L[ℝ] X →L[ℝ] F)
      (H := X →L[ℝ] X →L[ℝ] F) (T := fun T => T.flip) (f := D) isBoundedLinearMap_flip hD)
    (aestronglyMeasurable_of_isBoundedBilinearMap (F := X →L[ℝ] F) (G := X →L[ℝ] F)
      (H := X →L[ℝ] X →L[ℝ] F) (f := a) (g := a) (B := fun q => L.bilinearComp q.1 q.2)
      (isBoundedBilinearMap_bilinearComp L) ha ha)

end Bilinear

/-- The weak curvature is almost everywhere strongly measurable. -/
theorem HasCurvatureOn.aestronglyMeasurable [FiniteDimensional ℝ E]
    (h : S.HasCurvatureOn Ω A F μ) : AEStronglyMeasurable F (μ.restrict Ω) :=
  let ⟨_, hD, hFD⟩ := h
  (aestronglyMeasurable_sub_flip_add_bilinearComp S.lieBracketL
    hD.locallyIntegrableOn_deriv.aestronglyMeasurable
    hD.locallyIntegrableOn.aestronglyMeasurable).congr hFD.symm

/-- **The curvature of a rough potential lies in `L^{d/2}_loc`**, in dimension `d`. The bracket
`[A, A]` is locally `L^{d/2}` because `W^{1,d/2}_loc ⊆ L^d_loc`. -/
theorem HasCurvatureOn.memLpLoc [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (h : S.HasCurvatureOn Ω A F μ) (hA : S.IsRoughPotential Ω A μ) :
    MemLpLoc (finrank ℝ E / 2) Ω F μ := by
  obtain ⟨D, hD, hFD⟩ := h
  have : ENNReal.HolderTriple (finrank ℝ E) (finrank ℝ E) (finrank ℝ E / 2) := ⟨by
    rw [ENNReal.inv_div (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_two]⟩
  have hDp := memLpLoc_iff.1 (MemW1pLoc.memLpLoc_of_hasWeakFDerivOn hA hD)
  have hAd := memLpLoc_iff.1 hA.memLpLoc_finrank
  exact MemLpLoc.congr_ae (memLpLoc_iff.2 fun K hKΩ hK => memLp_sub_flip_add_bilinearComp
    S.lieBracketL (hDp K hKΩ hK) (hAd K hKΩ hK)) hFD.symm

end TauCeti.CompactMatrixStructureGroup
