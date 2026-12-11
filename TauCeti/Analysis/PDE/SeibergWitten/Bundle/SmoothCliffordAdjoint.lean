/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordIsomorphism
public import TauCeti.Topology.VectorBundle.Associated.LinearMap

/-!
# The adjoint of the Clifford map of a `Spinᶜ` structure as a smooth bundle map

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with positive half-spinor bundle `W⁺ = s.halfSpinorBundle o hQ b ρ hρ 1` and bundle of
two-vectors `Λ²_s = P ×_{Spinᶜ(4)} ⋀² V` (`TauCeti.SpinCStructure.twoFormBundle`), whose fibres are
identified with `⋀² (E x)` (`TauCeti.SpinCStructure.twoFormEquiv`). On every fibre the adjoint
`τ_x : End_ℂ (W⁺_x) → Λ⁺_x` of the Clifford map `C_x(α) = C(iα)` for the real Hilbert–Schmidt
pairing `Re tr (T* U)` (`TauCeti.SpinCStructure.cliffordRestrictionAdjoint`) is the model adjoint
`τ` read in a frame. The Clifford map itself is a smooth bundle map
(`TauCeti.SpinCStructure.contMDiff_cliffordRestrictionTwoFormBundle`); this file proves that `τ`
is one too: it sends `C^n` families of complex endomorphisms of `W⁺` to `C^n` families of
two-vectors (`ContMDiff.cliffordRestrictionAdjoint`). On the trace-free self-adjoint
endomorphisms, `τ_x / 4` is the inverse of the Clifford isomorphism
`Λ⁺_x ≃ {T | T* = T, tr T = 0}` (`TauCeti.SpinCStructure.cliffordRestrictionEquiv_symm_apply`), so
this is the smoothness of the inverse of the Clifford isomorphism, up to the factor `1 / 4`.

Smoothness is measured, as for the Clifford map and the quadratic two-form of `s`
(`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap`), in the charts of the associated
bundles `W⁺` and `Λ²_s`, which are those of the principal bundle of `s`; no smoothness of the
principal bundle itself is used.

**Smoothness of endomorphisms.** The complex endomorphisms of `W⁺_x` are real endomorphisms, and a
family `T` of them is measured in the real Hom bundle `Hom (W⁺, W⁺)`, the bundle in which the
Clifford map takes its values: `T` is `C^n` when `x ↦ T x`, viewed as a real-linear map, is a
`C^n` family in `Hom (W⁺, W⁺)`.

**The proof.** Fix a base point `x₀` and let `p(x)` be the point of the principal bundle over `x`
with coordinate `1` in the preferred chart at `x₀`. In the preferred charts at `x₀`, a fibre map
`T` reads `[p(x), -]⁻¹ T [p(x), -]` (`TauCeti.AssociatedBundle.inCoordinates_apply_eq`), and the
class `[p(x), α]` of a model two-vector reads `α`. Evaluating `τ_x` in the frame `p(x)`
(`TauCeti.SpinCStructure.coe_cliffordRestrictionAdjoint_eq`), the coordinate of `τ_x (T x)` is the
model adjoint applied to the coordinate of `T x`. The model adjoint is a real-linear map on the
complex endomorphisms of the model; composed with a real-linear left inverse of the inclusion of
complex endomorphisms into real ones, which the finite dimension makes continuous, it becomes a
continuous linear map of the coordinates of `T`, which are `C^n` by assumption.

## Main results

* `ContMDiffWithinAt.cliffordRestrictionAdjoint`, `ContMDiffAt.cliffordRestrictionAdjoint`,
  `ContMDiffOn.cliffordRestrictionAdjoint`, `ContMDiff.cliffordRestrictionAdjoint`: the adjoint `τ`
  of the Clifford map preserves `C^n` families of complex endomorphisms of `W⁺`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle Module TauCeti CliffordAlgebra
open scoped Manifold ContDiff Topology

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Fact (finrank ℝ (E x) = 4)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_smoothCliffordAdjoint : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

/-- The model adjoint `τ`, read on the complex endomorphisms of the model positive half-spinors
`S⁺` through `toPositiveHalfSpinors`, factors through a continuous real-linear map of the real
endomorphisms of `S⁺`. -/
private theorem exists_cliffordRestrictionAdjoint_restrictScalars :
    ∃ M : (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1) →L[ℝ]
        TwoFormModel hQ b,
      ∀ T : o.HalfSpinModel hQ b ρ hρ 1 →L[ℂ] o.HalfSpinModel hQ b ρ hρ 1,
        M (T.restrictScalars ℝ) = (TwoFormModel.toExteriorPower (hQ := hQ) (b := b)).symm
          (SeibergWitten.cliffordRestrictionAdjoint o ρ hkl
            ((toPositiveHalfSpinors o hQ b ρ hρ).toContinuousLinearEquiv.conjContinuousAlgEquiv
              T)) := by
  set S := o.HalfSpinModel hQ b ρ hρ 1
  have : FiniteDimensional ℝ S := Module.Finite.trans ℂ S
  set e := (toPositiveHalfSpinors o hQ b ρ hρ).toContinuousLinearEquiv.conjContinuousAlgEquiv
  -- The model adjoint read through `toPositiveHalfSpinors`, as a real-linear map.
  let τ₀ : (S →L[ℂ] S) →ₗ[ℝ] TwoFormModel hQ b :=
    { toFun T := (TwoFormModel.toExteriorPower (hQ := hQ) (b := b)).symm
        (SeibergWitten.cliffordRestrictionAdjoint o ρ hkl (e T))
      map_add' T U := by simp
      map_smul' r T := by
        -- The real scalars act through the complex ones, for which `e` is linear.
        rw [LinearMapClass.map_smul_of_tower (R := ℝ) (S := ℂ) e r T]
        simp }
  -- A real-linear left inverse of the inclusion of complex endomorphisms into real ones.
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (ContinuousLinearMap.restrictScalarsₗ ℂ S S ℝ ℝ)
    (LinearMap.ker_eq_bot.2 fun T U h ↦ ContinuousLinearMap.ext fun v ↦
      DFunLike.congr_fun h v)
  refine ⟨LinearMap.toContinuousLinearMap (τ₀ ∘ₗ L), fun T ↦ ?_⟩
  have hT := LinearMap.congr_fun hL T
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_restrictScalarsₗ] at hT
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, hT]
  -- What remains is the definition of `τ₀`.
  rfl

/-- **The adjoint of the Clifford map in preferred charts.** Over a point `x` of the base set of the
preferred chart of `P` at `x₀`, the coordinate of `τ_x(T)` in the preferred chart of `Λ²_s` at
`x₀` is the image under `M` of the coordinate of `T` in the preferred charts of `W⁺` at `x₀`. -/
private theorem trivializationAt_twoFormEquiv_cliffordRestrictionAdjoint_snd
    (s : SpinCStructure F E 4)
    {M : (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1) →L[ℝ] TwoFormModel hQ b}
    (hM : ∀ T : o.HalfSpinModel hQ b ρ hρ 1 →L[ℂ] o.HalfSpinModel hQ b ρ hρ 1,
      M (T.restrictScalars ℝ) = (TwoFormModel.toExteriorPower (hQ := hQ) (b := b)).symm
        (SeibergWitten.cliffordRestrictionAdjoint o ρ hkl
          ((toPositiveHalfSpinors o hQ b ρ hρ).toContinuousLinearEquiv.conjContinuousAlgEquiv T)))
    {x₀ x : X} (hx : x ∈ (trivializationAt SpinC s.P x₀).baseSet)
    (T : s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℂ] s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (trivializationAt (TwoFormModel hQ b) (s.twoFormBundle hQ b) x₀
        ⟨x, s.twoFormEquiv hQ b x (s.cliffordRestrictionAdjoint o hQ b ρ hρ x T)⟩).2 =
      M (ContinuousLinearMap.inCoordinates (o.HalfSpinModel hQ b ρ hρ 1)
        (s.halfSpinorBundle o hQ b ρ hρ 1) (o.HalfSpinModel hQ b ρ hρ 1)
        (s.halfSpinorBundle o hQ b ρ hρ 1) x₀ x x₀ x (T.restrictScalars ℝ)) := by
  set p : s.P x := (trivializationAt SpinC s.P x₀).symm x 1
  set e := AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC
    (F := o.HalfSpinModel hQ b ρ hρ 1) p
  -- In the preferred charts, `T` reads `[p, -]⁻¹ T [p, -]`.
  have hcoord : ContinuousLinearMap.inCoordinates (o.HalfSpinModel hQ b ρ hρ 1)
      (s.halfSpinorBundle o hQ b ρ hρ 1) (o.HalfSpinModel hQ b ρ hρ 1)
      (s.halfSpinorBundle o hQ b ρ hρ 1) x₀ x x₀ x (T.restrictScalars ℝ) =
        (e.toContinuousLinearEquiv.conjContinuousAlgEquiv.symm T).restrictScalars ℝ := by
    ext v
    rw [AssociatedBundle.inCoordinates_apply_eq hx,
      AssociatedBundle.mkContinuousLinearEquiv_symm_apply_eq_mkLinearIsometryEquiv_symm (𝕜 := ℂ)]
    simp only [e, p, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.symm_conjContinuousAlgEquiv,
      ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, ContinuousLinearEquiv.symm_symm,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      AssociatedBundle.mkLinearIsometryEquiv_apply]
  -- Conjugating by `p` and then by the model identification is conjugating by their composite.
  have hconj : (toPositiveHalfSpinors o hQ b ρ hρ).toContinuousLinearEquiv.conjContinuousAlgEquiv
      (e.toContinuousLinearEquiv.conjContinuousAlgEquiv.symm T) =
        (((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans e).toContinuousLinearEquiv
          |>.conjContinuousAlgEquiv).symm T := by
    ext w
    simp
  -- In the preferred chart of `Λ²_s` at `x₀`, the class `[p, α]` reads `α`.
  have hchart (α : TwoFormModel hQ b) :
      (trivializationAt (TwoFormModel hQ b) (s.twoFormBundle hQ b) x₀
        ⟨x, AssociatedBundle.mk SpinC p α⟩).2 = α := by
    rw [AssociatedBundle.trivializationAt_mk_snd hx,
      (trivializationAt SpinC s.P x₀).apply_mk_symm hx, one_smul]
  -- Read `τ_x (T)` in the frame `p`, and `T` in the preferred charts.
  rw [twoFormEquiv_apply s p, coe_cliffordRestrictionAdjoint_eq s p, hchart, hcoord, hM, hconj]
  -- Both sides are the model adjoint of `T` read in the frame `p`, up to the frame change.
  rw [LinearIsometryEquiv.toLinearEquiv_symm, exteriorPower.map_map_symm]

end TauCeti.SpinCStructure

/-! ### Smooth families -/

section Smooth

open TauCeti TauCeti.SpinCStructure Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Fact (finrank ℝ (E x) = 4)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {s : SpinCStructure F E 4} {f : M → X}
  {T : ∀ m, s.halfSpinorBundle o hQ b ρ hρ 1 (f m) →L[ℂ] s.halfSpinorBundle o hQ b ρ hρ 1 (f m)}
  {t : Set M} {m₀ : M}

/-- **The adjoint of the Clifford map preserves families `C^n` within a set at a point**: if a
family `T` of complex endomorphisms of `W⁺` over a base map is `C^n` within `t` at `m₀`, as a family
in the real Hom bundle `Hom (W⁺, W⁺)`, so is the family `τ(T)` of two-vectors. -/
theorem ContMDiffWithinAt.cliffordRestrictionAdjoint
    (hT : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1)
        (E := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ 1 x)
        (f m) ((T m).restrictScalars ℝ)) t m₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m)
          (s.cliffordRestrictionAdjoint o hQ b ρ hρ (f m) (T m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) t m₀ := by
  rw [contMDiffWithinAt_hom_bundle] at hT
  obtain ⟨hf, hcoord⟩ := hT
  obtain ⟨L, hL⟩ := exists_cliffordRestrictionAdjoint_restrictScalars (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ)
  rw [contMDiffWithinAt_totalSpace_iff]
  refine ⟨hf, ?_⟩
  -- Near `m₀`, the coordinate of `τ(T)` is `L` applied to the coordinate of `T`.
  have hx₀ : f m₀ ∈ (trivializationAt SpinC s.P (f m₀)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (f m₀)
  have hnhds : ∀ᶠ m in 𝓝[t] m₀, f m ∈ (trivializationAt SpinC s.P (f m₀)).baseSet :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt SpinC s.P (f m₀)).open_baseSet.mem_nhds hx₀)
  refine ((L.contMDiff.contMDiffAt).comp_contMDiffWithinAt m₀ hcoord).congr_of_eventuallyEq ?_
    (trivializationAt_twoFormEquiv_cliffordRestrictionAdjoint_snd s hL hx₀ (T m₀))
  filter_upwards [hnhds] with m hm
  exact trivializationAt_twoFormEquiv_cliffordRestrictionAdjoint_snd s hL hm (T m)

/-- **The adjoint of the Clifford map preserves families `C^n` at a point.** -/
theorem ContMDiffAt.cliffordRestrictionAdjoint
    (hT : ContMDiffAt IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1)
        (E := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ 1 x)
        (f m) ((T m).restrictScalars ℝ)) m₀) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m)
          (s.cliffordRestrictionAdjoint o hQ b ρ hρ (f m) (T m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) m₀ :=
  ContMDiffWithinAt.cliffordRestrictionAdjoint hT

/-- **The adjoint of the Clifford map preserves families `C^n` on a set.** -/
theorem ContMDiffOn.cliffordRestrictionAdjoint
    (hT : ContMDiffOn IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1)
        (E := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ 1 x)
        (f m) ((T m).restrictScalars ℝ)) t) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m)
          (s.cliffordRestrictionAdjoint o hQ b ρ hρ (f m) (T m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) t :=
  fun m hm ↦ (hT m hm).cliffordRestrictionAdjoint

/-- **The adjoint of the Clifford map preserves smooth families**: for a `C^n` family `T` of
complex endomorphisms of `W⁺` over a base map, measured in the real Hom bundle `Hom (W⁺, W⁺)`,
`τ(T)` is a `C^n` family of two-vectors. In particular `τ` sends `C^n` sections of the complex
endomorphisms of `W⁺` to `C^n` sections of `Λ²_s`. -/
theorem ContMDiff.cliffordRestrictionAdjoint
    (hT : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1)
        (E := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ 1 x)
        (f m) ((T m).restrictScalars ℝ))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m)
          (s.cliffordRestrictionAdjoint o hQ b ρ hρ (f m) (T m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) :=
  fun m ↦ (hT m).cliffordRestrictionAdjoint

end Smooth
