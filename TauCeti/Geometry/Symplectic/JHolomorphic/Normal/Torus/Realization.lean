/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.LineFrame
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Smul
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.StructureChange
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Generic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ZerothOrder
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Cutoff
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Path

/-!
# Realizing normal operators of an embedded torus by compatible almost complex structures

Let `C = ℂ ⧸ Λ` be a complex torus and `f : C → X` a pseudoholomorphic embedding for an almost
complex structure `J` compatible with a two-form `σ`, whose normal bundle is a complex line bundle
with a smooth nowhere vanishing section `e`. Read in the frame `e`, the normal Cauchy–Riemann
operator of `f` is `∂bar + ν + μ conj` with smooth functions `ν` and `μ` on `C`
(`TauCeti.torusLinearCoeff` and `TauCeti.torusConjCoeff` of `TauCeti.lineFrameOperator`). This file
shows that the coefficients can be moved arbitrarily by moving `J`.

* **Realization.** For all smooth `a` and `b` on `C` and every neighbourhood `V` of the torus, there
  is a structure `J'` compatible with `σ`, equal to `J` on the torus and outside `V`, for which the
  torus is still pseudoholomorphic and the normal operator in the frame `e` is
  `∂bar + (ν + a) + (μ + b) conj`
  (`TauCeti.SmoothEmbedding.exists_compatible_torusCoeff_eq_add`). The structure `J'` is the end
  `J' 1` of a family `J' t` with `J' 0 = J`, continuous for the `C^∞` topology, that realizes
  `∂bar + (ν + t a) + (μ + t b) conj`
  (`TauCeti.SmoothEmbedding.exists_continuousOn_compatible_torusCoeff_eq_add`). So small changes of
  the coefficients along `(a, b)` are realized by small changes of `J`.
* **Smooth paths.** The change can also be made along a path `J' t`, for all real `t`, that is
  jointly smooth in `t` and the point and starts at `J`, with normal operators
  `∂bar + (ν + θ a) + (μ + θ b) conj`, where `θ = smoothTransition t` increases from `0` to `1`
  (`TauCeti.SmoothEmbedding.exists_path_compatible_torusCoeff_eq_add`).
* **Nondegeneracy.** In particular there is such a `J'` for which the normal operator, twisted by
  any of the four real sign lines of the torus, is nondegenerate: all twisted signs
  `TauCeti.torusTwistSign`, which are zero exactly for degenerate operators, are nonzero, in every
  smooth normal frame
  (`TauCeti.SmoothEmbedding.exists_compatible_forall_torusTwistSign_ne_zero`).
* **Framed tori.** For a framed torus (`TauCeti.NormallyFramedTorus`) the normal operator depends
  only on the structure near the torus
  (`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_eventuallyEq`), and a family `J' t` as
  above shifts its antilinear coefficient `μ` by `t`
  (`TauCeti.NormallyFramedTorus.exists_continuousOn_compatible_torusConjCoeff_eq_add`).

**Proof.** Take a compatible variation `η` of `J` that vanishes along the torus and whose normal
derivative on `∂f` is `c e ↦ (a c + b conj c) e`, and let `J' = (1 + η)⁻¹ J (1 + η)` near the torus.
The normal operator changes by exactly the normal derivative of `η` on `∂f`
(`TauCeti.SmoothEmbedding.exists_torusCoeff_eq_add_of_one_add_mul_eq`), and `t η` in place of `η`
gives the family. The smooth path is the Cayley path from `J` to `J'`, which near the torus is
`(1 + θ η)⁻¹ J (1 + θ η)`. For the nondegeneracy statement, twisted operators become nondegenerate
after changing `ν` by a suitable smooth function
(`TauCeti.exists_contMDiff_forall_norm_lt_forall_torusTwistSign_ne_zero`), and the realization
statement realizes the change.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the nondegeneracy conditions on the tori of square zero).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.2 (transversality by variation of the almost complex structure).
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

open SmoothAlmostComplexStructure

namespace SmoothEmbedding

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  {W P H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  {σ : SmoothTwoForm I' X}
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ Λ) X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ W - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The standard complex structure of the torus. -/
local notation "jΛ" => (ofComplexManifold ℂ (ℂ ⧸ Λ))

omit [IsZLattice ℝ Λ.toIntSubmodule] [FiniteDimensional ℝ W] [I'.Boundaryless] [T2Space X]
  [SigmaCompactSpace X] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- The derivative of `f` on the constant vector field `1` of the torus is a smooth field along
`f`. -/
private theorem contMDiff_mfderiv_apply_one :
    ContMDiff 𝓘(ℝ, ℂ) I'.tangent ∞ fun x : ℂ ⧸ Λ ↦
      TotalSpace.mk' W (f x) (mfderiv 𝓘(ℝ, ℂ) I' f x (1 : ℂ)) := by
  have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun x : ℂ ⧸ Λ ↦ (⟨x, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) (ℂ ⧸ Λ)) :=
    fun x ↦ AddSubgroup.contMDiffAt_vectorField_quotient_iff.2 contMDiffAt_const
  exact (f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp h

omit [IsZLattice ℝ Λ.toIntSubmodule] [T2Space X] [SigmaCompactSpace X]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The normal operator on constant multiples of a frame, after a Cayley change of `J`.** Let `J'`
be the structure with Cayley coordinate `η` near `f x`, where `η` vanishes at `f x`, and let the
frames `e` for `J` and `e'` for `J'` have the same underlying normal vectors. If the derivative of
`η` in the direction `c e x` sends `∂f` to a vector with normal class `z e x`, then the normal
operators read in the frames differ by `z` on the constant `c`. -/
private theorem lineFrameOperator_const_apply_one_eq_add
    {J' : SmoothAlmostComplexStructure I' X}
    (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {η : Cₛ^∞⟮I'; W →L[ℝ] W, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x} (he : ∀ x, e x ≠ 0)
      {e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x} (he' : ∀ x, e' x ≠ 0),
      (∀ x, (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (e' x) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x)) →
      (∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x)) →
      ∀ {x : ℂ ⧸ Λ} {c z : ℂ}, η (f x) = 0 →
      (∀ᶠ y in 𝓝 (f x), η y * J.toEndomorphism y = -(J.toEndomorphism y * η y)) →
      (∀ᶠ y in 𝓝 (f x), (1 + η y) * J'.toEndomorphism y = J.toEndomorphism y * (1 + η y)) →
      f.isImmersion.normalClass x hn (sectionLinearization (F := W →L[ℝ] W)
          (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
          (f.normalRepresentative x hn
            ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x (c • e x)))
          (mfderiv 𝓘(ℝ, ℂ) I' f x (1 : ℂ))) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (z • e x) →
      lineFrameOperator e' he' (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ') (fun _ ↦ c) x
          (1 : ℂ) =
        lineFrameOperator e he (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ) (fun _ ↦ c) x
          (1 : ℂ) + z := by
  intro e he e' he' hee hval x c z h0 hanti hJη hz
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- The complex structures of the two normal lines agree, so the frames have the same multiples.
  have hsmul (z : ℂ) (x : ℂ ⧸ Λ) :
      (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (z • e' x) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (z • e x) := by
    rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul,
      Bundle.ContinuousComplexStructure.fiberEquiv_smul, hee, normalComplexStructure_apply,
      normalComplexStructure_apply, normalComplexStructureAt_congr (hval x) (hJ' x) (hJ x)]
  have h := fiberEquiv_normalCauchyRiemannOperator_eq_add_of_one_add_mul_eq (P := P)
    (j := jΛ) hdim hJ hJ' (fun y ↦ (f.normalComplexStructure hn J hdim hJ).fiberEquiv y (c • e y))
    h0 hanti hJη (1 : ℂ)
  have h₁ : (fun y ↦ ((f.normalComplexStructure hn J' hdim hJ').fiberEquiv y).symm
      ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y (c • e y))) = fun y ↦ c • e' y :=
    funext fun y ↦ by rw [← hsmul, ContinuousLinearEquiv.symm_apply_apply]
  have h₂ : (fun y ↦ ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y).symm
      ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y (c • e y))) = fun y ↦ c • e y :=
    funext fun y ↦ ContinuousLinearEquiv.symm_apply_apply _ _
  rw [hz, h₁, h₂] at h
  have k' := apply_smul_eq_lineFrameOperator_smul e' he'
    (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ') (fun _ ↦ c) x (1 : ℂ)
  have k := apply_smul_eq_lineFrameOperator_smul e he
    (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ) (fun _ ↦ c) x (1 : ℂ)
  refine smul_left_injective ℂ (he x)
    (((f.normalComplexStructure hn J hdim hJ).fiberEquiv x).injective ?_)
  refine (hsmul _ x).symm.trans ((congrArg _ k'.symm).trans (h.trans ?_))
  refine (congrArg (· + _) (congrArg _ k)).trans ?_
  rw [← map_add, ← add_smul]

omit [T2Space X] [SigmaCompactSpace X] [IsZLattice ℝ Λ.toIntSubmodule]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The coefficients of the normal operator after a Cayley change of `J`.** Let `η` be a smooth
section of the endomorphisms that vanishes along the pseudoholomorphic torus `f` and anticommutes
with `J` near it, and let `J'` satisfy `(1 + η) J' = J (1 + η)` near the torus (so `J' = J` along
it). If the derivative of `η` in the direction of the normal vector `c e` sends `∂f`
to a vector with normal class `(a c + b conj c) e`, then `f` is pseudoholomorphic for `J'`, and the
coefficients `ν` and `μ` of its normal operator change to `ν + a` and `μ + b`. Here the frame `e'`
for `J'` consists of the same normal vectors as `e`. -/
theorem exists_torusCoeff_eq_add_of_one_add_mul_eq (hf : IsPseudoholomorphic jΛ J f)
    {J' : SmoothAlmostComplexStructure I' X}
    {η : Cₛ^∞⟮I'; W →L[ℝ] W, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯}
    (hη : ∀ᶠ y in 𝓝ˢ (range f), η y * J.toEndomorphism y = -(J.toEndomorphism y * η y))
    (hη0 : ∀ x, η (f x) = 0)
    (hJη : ∀ᶠ y in 𝓝ˢ (range f), (1 + η y) * J'.toEndomorphism y = J.toEndomorphism y * (1 + η y))
    {a b : ℂ ⧸ Λ → ℂ} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x} (he : ∀ x, e x ≠ 0),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      (∀ x (c : ℂ), f.isImmersion.normalClass x hn (sectionLinearization (F := W →L[ℝ] W)
          (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
          (f.normalRepresentative x hn
            ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x (c • e x)))
          (mfderiv 𝓘(ℝ, ℂ) I' f x (1 : ℂ))) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x ((a x * c + b x * conj c) • e x)) →
      ∃ (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn))
        (e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x) (he' : ∀ x, e' x ≠ 0),
        IsPseudoholomorphic jΛ J' f ∧
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y)) ∧
        (∀ x, (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (e' x) =
          (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x)) ∧
        torusLinearCoeff (lineFrameOperator e' he'
            (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ')) =
          torusLinearCoeff (lineFrameOperator e he
            (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + a ∧
        torusConjCoeff (lineFrameOperator e' he'
            (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ')) =
          torusConjCoeff (lineFrameOperator e he
            (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + b := by
  intro e he hes hηe
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  -- At the points of the torus, where `η` vanishes, the Cayley relation reads `J' = J`.
  have hval (x : ℂ ⧸ Λ) : J'.toEndomorphism (f x) = J.toEndomorphism (f x) := by
    simpa [hη0 x] using hJη.self_of_nhdsSet _ (mem_range_self x)
  have hf' : IsPseudoholomorphic jΛ J' f :=
    isPseudoholomorphic_iff.2 fun x ↦ (hf.isPseudoholomorphicAt x).congr_target (hval x).symm
  have hJ' (x : ℂ ⧸ Λ) :=
    mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf'.isPseudoholomorphicAt x)
  let e' (x : ℂ ⧸ Λ) : (f.normalComplexStructure hn J' hdim hJ').Fiber x :=
    ((f.normalComplexStructure hn J' hdim hJ').fiberEquiv x).symm
      ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x))
  have hee (x : ℂ ⧸ Λ) : (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (e' x) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have he' (x : ℂ ⧸ Λ) : e' x ≠ 0 := by simpa [e'] using he x
  have key (c : ℂ) (x : ℂ ⧸ Λ) := f.lineFrameOperator_const_apply_one_eq_add J hn hdim hJ hJ' he he'
    hee hval (hη0 x) (nhds_le_nhdsSet (mem_range_self x) hη)
    (nhds_le_nhdsSet (mem_range_self x) hJη) (hηe x c)
  refine ⟨hJ', e', he', hf', ?_, hee, torusLinearCoeff_eq_add_of_apply_const key,
    torusConjCoeff_eq_add_of_apply_const key⟩
  exact (f.normalComplexStructure hn J' hdim hJ').contMDiff_section_fiberEquiv_symm ℂ
    (f.contMDiff_normalComplexStructure hn J' hm hdim hJ')
    ((f.normalComplexStructure hn J hdim hJ).contMDiff_section_fiberEquiv ℂ
      (f.contMDiff_normalComplexStructure hn J hm hdim hJ) hes)

omit [IsZLattice ℝ Λ.toIntSubmodule] [T2Space X] [SigmaCompactSpace X] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- If the derivative of `η` in the direction `c u` sends `∂f` to a vector with normal class
`(a c + b conj c) u`, then for real `t` the derivative of `t η` sends it to one with normal class
`(t a c + t b conj c) u`. -/
private theorem normalClass_sectionLinearization_const_smul
    {η : Cₛ^∞⟮I'; W →L[ℝ] W, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯} (t : ℝ)
    {x : ℂ ⧸ Λ} {a b c : ℂ} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {u : (f.normalComplexStructure hn J hdim hJ).Fiber x} {v w : TangentSpace I' (f x)},
      f.isImmersion.normalClass x hn (sectionLinearization (F := W →L[ℝ] W)
          (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x) v w) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x ((a * c + b * conj c) • u) →
      f.isImmersion.normalClass x hn (sectionLinearization (F := W →L[ℝ] W)
          (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id (t • η) (f x)
          v w) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x
          (((t • a) * c + (t • b) * conj c) • u) := by
  intro u v w h
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hs := sectionLinearization_const_smul (F := W →L[ℝ] W) (IM := I') (b := _root_.id)
    (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) (s := η) t
    (x := f x) continuousAt_id v
  have hab : ((t • a) * c + (t • b) * conj c) • u = t • ((a * c + b * conj c) • u) := by
    rw [← smul_assoc]
    congr 1
    simp only [Complex.real_smul]
    ring
  rw [hab, ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x).map_smul, ← h,
    ← map_smul, ContMDiffSection.coe_smul, Pi.smul_def, hs, smul_apply]

/-- **Realization of zeroth-order changes of the normal operator by continuous families.** Let `f`
be a pseudoholomorphic embedding of the torus for a structure `J` compatible with `σ`, with a smooth
normal frame `e`. For smooth functions `a` and `b` on the torus and an open set `V` containing its
image, there is a family `J' t` of structures compatible with `σ`, for `-1 ≤ t ≤ 1`, continuous for
the `C^∞` topology and starting at `J' 0 = J`, whose members equal `J` on the torus and outside `V`,
for which `f` is pseudoholomorphic and whose normal operators have the coefficients `ν + t a` and
`μ + t b`, where `ν` and `μ` are those of `J`. Here the frame `e'` for `J' t` consists of the same
normal vectors as `e`. -/
theorem exists_continuousOn_compatible_torusCoeff_eq_add {ι : Type*}
    (E : ι → Trivialization (W →L[ℝ] W)
      (π (W →L[ℝ] W) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
    [∀ i, MemTrivializationAtlas (E i)]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic jΛ J f)
    {V : Set X} (hV : IsOpen V) (hfV : range f ⊆ V) {a b : ℂ ⧸ Λ → ℂ}
    (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := SmoothAlmostComplexStructure.frameTopology E U hU
    ∀ {e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x} (he : ∀ x, e x ≠ 0),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ∃ J' : ℝ → SmoothAlmostComplexStructure I' X, ContinuousOn J' (Icc (-1) 1) ∧ J' 0 = J ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, σ.Compatible (J' t) ∧
        (∀ y ∉ V, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
        (∀ x, (J' t).toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
        ∃ (hJ' : ∀ x, MapsTo (J' t (f x)) (f.isImmersion.tangentRange x hn)
            (f.isImmersion.tangentRange x hn))
          (e' : Π x, (f.normalComplexStructure hn (J' t) hdim hJ').Fiber x) (he' : ∀ x, e' x ≠ 0),
          IsPseudoholomorphic jΛ (J' t) f ∧
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y)) ∧
          (∀ x, (f.normalComplexStructure hn (J' t) hdim hJ').fiberEquiv x (e' x) =
            (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x)) ∧
          torusLinearCoeff (lineFrameOperator e' he'
              (f.normalCauchyRiemannOperator P hn jΛ (J' t) hdim hJ')) =
            torusLinearCoeff (lineFrameOperator e he
              (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + t • a ∧
          torusConjCoeff (lineFrameOperator e' he'
              (f.normalCauchyRiemannOperator P hn jΛ (J' t) hdim hJ')) =
            torusConjCoeff (lineFrameOperator e he
              (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + t • b := by
  intro e he hes
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hcl : IsClosed (range f) := (isCompact_range f.contMDiff.continuous).isClosed
  obtain ⟨η, hη, hη0, hηe⟩ :=
    f.exists_contMDiffSection_compatibleTangentSpace_normalClass_eq J hn hdim hJ h₀ hcl
      f.contMDiff_mfderiv_apply_one (fun x h ↦ one_ne_zero (α := ℂ)
        (f.isImmersion.mfderiv_injective hn x (h.trans (map_zero _).symm))) ha hb he hes
  obtain ⟨J', hJ'c, hJ'0, hJ'⟩ := h₀.exists_continuousOn_compatible_one_add_mul_eq E U hU hcover hη
    hcl hV hfV (by rintro _ ⟨x, rfl⟩; exact hη0 x)
  have hanti (y : X) : η y * J.toEndomorphism y = -(J.toEndomorphism y * η y) := by
    ext v
    simpa using (SymplecticForm.mem_compatibleTangentSpace.1 (hη y)).1 v
  refine ⟨J', hJ'c, hJ'0, fun t ht ↦ ?_⟩
  obtain ⟨hJ'σ, hJ'V, hJ'f, hJη⟩ := hJ' t ht
  have hval (x : ℂ ⧸ Λ) : (J' t).toEndomorphism (f x) = J.toEndomorphism (f x) :=
    hJ'f _ (mem_range_self x)
  refine ⟨hJ'σ, hJ'V, hval, f.exists_torusCoeff_eq_add_of_one_add_mul_eq J hn hdim hJ hf
    (η := t • η) (.of_forall fun y ↦ by simp [hanti y]) (fun x ↦ by simp [hη0 x]) hJη he hes
    fun x c ↦ f.normalClass_sectionLinearization_const_smul J hn hdim hJ t (hηe x c)⟩

/-- **Realization of zeroth-order changes of the normal operator by smooth paths.** Let `f` be a
pseudoholomorphic embedding of the torus for a structure `J` compatible with `σ`, with a smooth
normal frame `e`. For smooth functions `a` and `b` on the torus and an open set `U` containing its
image, there is a path `J' t` of structures compatible with `σ`, jointly smooth in the time and the
point and equal to `J` for `t ≤ 0`, such that every `J' t` is equal to `J` on the torus and outside
`U`, the map `f` is pseudoholomorphic for `J' t`, and the normal operator of `f` for `J' t` has the
coefficients `ν + θ a` and `μ + θ b`, where `θ = smoothTransition t` and `ν` and `μ` are the
coefficients for `J`. For `t = 1` these are `ν + a` and `μ + b`. Here the frame `e'` for `J' t`
consists of the same normal vectors as `e`. -/
theorem exists_path_compatible_torusCoeff_eq_add (h₀ : σ.Compatible J)
    (hf : IsPseudoholomorphic jΛ J f) {U : Set X} (hU : IsOpen U) (hfU : range f ⊆ U)
    {a b : ℂ ⧸ Λ → ℂ} (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x} (he : ∀ x, e x ≠ 0),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ∃ J' : ℝ → SmoothAlmostComplexStructure I' X,
        ContMDiff (𝓘(ℝ).prod I') (I'.prod 𝓘(ℝ, W →L[ℝ] W)) ∞
          (fun q : ℝ × X ↦ TotalSpace.mk' (W →L[ℝ] W)
            (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2
            ((J' q.1).toEndomorphism q.2)) ∧
        (∀ t ≤ 0, J' t = J) ∧
        ∀ t, ∃ (hJ' : ∀ x, MapsTo (J' t (f x)) (f.isImmersion.tangentRange x hn)
            (f.isImmersion.tangentRange x hn))
          (e' : Π x, (f.normalComplexStructure hn (J' t) hdim hJ').Fiber x) (he' : ∀ x, e' x ≠ 0),
          σ.Compatible (J' t) ∧ IsPseudoholomorphic jΛ (J' t) f ∧
          (∀ y ∉ U, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
          (∀ x, (J' t).toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y)) ∧
          (∀ x, (f.normalComplexStructure hn (J' t) hdim hJ').fiberEquiv x (e' x) =
            (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x)) ∧
          torusLinearCoeff (lineFrameOperator e' he'
              (f.normalCauchyRiemannOperator P hn jΛ (J' t) hdim hJ')) =
            torusLinearCoeff (lineFrameOperator e he
              (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + Real.smoothTransition t • a ∧
          torusConjCoeff (lineFrameOperator e' he'
              (f.normalCauchyRiemannOperator P hn jΛ (J' t) hdim hJ')) =
            torusConjCoeff (lineFrameOperator e he
              (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + Real.smoothTransition t • b := by
  intro e he hes
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hcl : IsClosed (range f) := (isCompact_range f.contMDiff.continuous).isClosed
  obtain ⟨η, hη, hη0, hηe⟩ :=
    f.exists_contMDiffSection_compatibleTangentSpace_normalClass_eq J hn hdim hJ h₀ hcl
      f.contMDiff_mfderiv_apply_one (fun x h ↦ one_ne_zero (α := ℂ)
        (f.isImmersion.mfderiv_injective hn x (h.trans (map_zero _).symm))) ha hb he hes
  obtain ⟨J₁, hJ₁σ, hJ₁U, hJ₁f, hJη⟩ := h₀.exists_compatible_one_add_mul_eq hη hcl hU hfU
    (by rintro _ ⟨x, rfl⟩; exact hη0 x)
  -- The path is the Cayley path from `J` to `J₁`; near the torus its Cayley coordinate is `θ η`.
  refine ⟨h₀.cayleyPath hJ₁σ.tames, h₀.contMDiff_cayleyPath hJ₁σ.tames,
    fun t ht ↦ h₀.cayleyPath_of_nonpos hJ₁σ.tames ht, fun t ↦ ?_⟩
  have hanti (y : X) : η y * J.toEndomorphism y = -(J.toEndomorphism y * η y) := by
    ext v
    simpa using (SymplecticForm.mem_compatibleTangentSpace.1 (hη y)).1 v
  obtain ⟨hJ', e', he', hf', hes', hee, hν, hμ⟩ :=
    f.exists_torusCoeff_eq_add_of_one_add_mul_eq J hn hdim hJ hf
      (J' := h₀.cayleyPath hJ₁σ.tames t) (η := Real.smoothTransition t • η)
      (a := Real.smoothTransition t • a) (b := Real.smoothTransition t • b)
      (.of_forall fun y ↦ by simp [hanti y]) (fun x ↦ by simp [hη0 x])
      (hJη.mono fun y hy ↦ h₀.one_add_smul_mul_cayleyPath hJ₁σ.tames (hanti y) hy t) he hes
      fun x c ↦ f.normalClass_sectionLinearization_const_smul J hn hdim hJ _ (hηe x c)
  exact ⟨hJ', e', he', h₀.compatible_cayleyPath hJ₁σ t, hf',
    fun y hy ↦ h₀.cayleyPath_toEndomorphism_of_eq hJ₁σ.tames (hJ₁U y hy) t,
    fun x ↦ h₀.cayleyPath_toEndomorphism_of_eq hJ₁σ.tames (hJ₁f _ (mem_range_self x)) t,
    hes', hee, hν, hμ⟩

/-- **Realization of zeroth-order changes of the normal operator.** Let `f` be a pseudoholomorphic
embedding of the torus for a structure `J` compatible with `σ`, with a smooth normal frame `e`. For
smooth functions `a` and `b` on the torus and an open set `V` containing its image, there is a
structure `J'` compatible with `σ`, equal to `J` on the torus and outside `V`, for which `f` is
pseudoholomorphic and whose normal operator has the coefficients `ν + a` and `μ + b`, where `ν` and
`μ` are those of `J`. Here the frame `e'` for `J'` consists of the same normal vectors as `e`. -/
theorem exists_compatible_torusCoeff_eq_add (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic jΛ J f)
    {V : Set X} (hV : IsOpen V) (hfV : range f ⊆ V) {a b : ℂ ⧸ Λ → ℂ}
    (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x} (he : ∀ x, e x ≠ 0),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ∃ (J' : SmoothAlmostComplexStructure I' X)
        (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn))
        (e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x) (he' : ∀ x, e' x ≠ 0),
        σ.Compatible J' ∧ IsPseudoholomorphic jΛ J' f ∧
        (∀ y ∉ V, J'.toEndomorphism y = J.toEndomorphism y) ∧
        (∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y)) ∧
        (∀ x, (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (e' x) =
          (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x)) ∧
        torusLinearCoeff (lineFrameOperator e' he'
            (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ')) =
          torusLinearCoeff (lineFrameOperator e he
            (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + a ∧
        torusConjCoeff (lineFrameOperator e' he'
            (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ')) =
          torusConjCoeff (lineFrameOperator e he
            (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + b := by
  intro e he hes
  obtain ⟨E, _, U, hU, hcover⟩ := ContMDiffSection.exists_covering_frames (M := X) (W →L[ℝ] W)
    (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)
  obtain ⟨J', -, -, h⟩ := f.exists_continuousOn_compatible_torusCoeff_eq_add J hn hdim hJ E U hU
    hcover h₀ hf hV hfV ha hb he hes
  obtain ⟨hσ, hJV, hval, hJ', e', he', hf', hes', hee, hν, hμ⟩ := h 1 (by simp)
  rw [one_smul] at hν hμ
  exact ⟨J' 1, hJ', e', he', hσ, hf', hJV, hval, hes', hee, hν, hμ⟩

/-- **Compatible structures with nondegenerate twisted normal operators.** Let `f` be a
pseudoholomorphic embedding of the torus for a structure `J` compatible with `σ`, whose complex
normal line bundle has a smooth nowhere vanishing section. In every neighbourhood `U` of the torus,
`J` can be changed to a structure `J'` compatible with `σ` and equal to `J` on the torus, for which
the normal line bundle still has such a section, and the twisted determinant signs of the normal
operator are nonzero for all sign characters `χ`, in every smooth normal frame. -/
theorem exists_compatible_forall_torusTwistSign_ne_zero [Finite (Λ →+ ZMod 2)]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic jΛ J f)
    {U : Set X} (hU : IsOpen U) (hfU : range f ⊆ U)
    (hframe : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∃ e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x, (∀ x, e x ≠ 0) ∧
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y))) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ (J' : SmoothAlmostComplexStructure I' X)
      (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
        (f.isImmersion.tangentRange x hn))
      (hf' : IsPseudoholomorphic jΛ J' f), σ.Compatible J' ∧
        (∀ y ∉ U, J'.toEndomorphism y = J.toEndomorphism y) ∧
        (∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
        (∃ e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x, (∀ x, e' x ≠ 0) ∧
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y))) ∧
        ∀ {e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x} (he' : ∀ x, e' x ≠ 0)
          (hes' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e' y))
          (χ : Λ →+ ZMod 2),
          torusTwistSign A
            (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J' hn
              hdim hJ' hf' he' hes').contMDiff_torusLinearCoeff
            (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J' hn
              hdim hJ' hf' he' hes').contMDiff_torusConjCoeff hp hp_top χ ≠ 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨e, he, hes⟩ := hframe
  have hD := f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J hn
    hdim hJ hf he hes
  obtain ⟨a, ha, -, hne⟩ := exists_contMDiff_forall_norm_lt_forall_torusTwistSign_ne_zero A
    hD.contMDiff_torusLinearCoeff hD.contMDiff_torusConjCoeff hp hp_top one_pos
  obtain ⟨J', hJ', e₁, he₁, hJ'σ, hf', hJ'U, hval, hes₁, -, hν, hμ⟩ :=
    f.exists_compatible_torusCoeff_eq_add J hn hdim hJ h₀ hf hU hfU ha
      (contMDiff_const (c := (0 : ℂ))) he hes
  refine ⟨J', hJ', hf', hJ'σ, hJ'U, hval, ⟨e₁, he₁, hes₁⟩, fun {e'} he' hes' χ ↦ ?_⟩
  rw [f.torusTwistSign_lineFrameOperator_normalCauchyRiemannOperator_eq J' hn hdim hJ' A hf' he₁ he'
    hes₁ hes' hp hp_top]
  -- The twisted signs depend only on the coefficients, which are `ν + a` and `μ`.
  have hcongr {ν₁ μ₁ ν₂ μ₂ : ℂ ⧸ Λ → ℂ} (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₁)
      (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₁) (hν₂ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₂)
      (hμ₂ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₂) (h₁ : ν₁ = ν₂) (h₂ : μ₁ = μ₂) :
      torusTwistSign A hν₁ hμ₁ hp hp_top χ = torusTwistSign A hν₂ hμ₂ hp hp_top χ := by
    subst h₁ h₂; rfl
  rw [hcongr _ _ (hD.contMDiff_torusLinearCoeff.add ha) hD.contMDiff_torusConjCoeff hν
    (hμ.trans (add_zero _))]
  exact hne χ

end SmoothEmbedding

/-! ### Framed tori -/

namespace NormallyFramedTorus

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

omit [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The normal operator of a torus depends only on the almost complex structure near it.** If `J'`
agrees with `J` near the image of a framed `J`-holomorphic torus `T`, then `T` is the image of a
framed `J'`-holomorphic torus with the same lattice and the same coefficients of the normal
operator. -/
theorem exists_torusCoeff_eq_of_eventuallyEq (T : NormallyFramedTorus J hW)
    {J' : SmoothAlmostComplexStructure I' X}
    (h : ∀ᶠ y in 𝓝ˢ (range T.toSmoothEmbedding), J'.toEndomorphism y = J.toEndomorphism y) :
    ∃ T' : NormallyFramedTorus J' hW, T'.lattice = T.lattice ∧
      range T'.toSmoothEmbedding = range T.toSmoothEmbedding ∧
      (∀ z : ℂ, torusLinearCoeff T'.normalOperator z = torusLinearCoeff T.normalOperator z) ∧
      ∀ z : ℂ, torusConjCoeff T'.normalOperator z = torusConjCoeff T.normalOperator z := by
  obtain ⟨hJ', e', he', hf', hes', -, hν, hμ⟩ :=
    T.toSmoothEmbedding.exists_torusCoeff_eq_add_of_one_add_mul_eq (P := ℂ) J (by simp)
      (by simp [hW]) _ T.isPseudoholomorphic (J' := J') (η := 0) (a := 0) (b := 0)
      (.of_forall (by simp))
      (by simp) (h.mono fun y hy ↦ by simp [hy]) T.frame_ne_zero T.contMDiff_frame
      (fun x c ↦ by
        have h0 : sectionLinearization (F := W →L[ℝ] W)
            (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id 0
            (T.toSmoothEmbedding x) = 0 := sectionLinearization_zero continuousAt_id
        rw [ContMDiffSection.coe_zero, h0, zero_apply, zero_apply, map_zero]
        simp)
  refine ⟨⟨T.lattice, T.toSmoothEmbedding, hf', e', he', hes'⟩, rfl, rfl, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hν z).trans (add_zero _)
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hμ z).trans (add_zero _)

variable [T2Space X] [SigmaCompactSpace X] {σ : SmoothTwoForm I' X} {ι : Type*}
  (E : ι → Trivialization (W →L[ℝ] W)
    (π (W →L[ℝ] W) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ i, MemTrivializationAtlas (E i)]
  (U : ι → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)

include hcover

/-- **Shifting the antilinear coefficient by a constant.** Let `J` be compatible with `σ` and let
`T` be a framed `J`-holomorphic torus, whose normal operator is `∂bar + ν + μ conj`. For every
neighbourhood `V` of its image there is a `C^∞`-continuous family `J' t`, for `-1 ≤ t ≤ 1`, of
structures compatible with `σ`, starting at `J' 0 = J` and equal to `J` on the torus and outside
`V`, for which the torus is pseudoholomorphic with normal operator `∂bar + ν + (μ + t) conj`. -/
theorem exists_continuousOn_compatible_torusConjCoeff_eq_add (T : NormallyFramedTorus J hW)
    (h₀ : σ.Compatible J) {V : Set X} (hV : IsOpen V) (hTV : range T.toSmoothEmbedding ⊆ V) :
    letI := frameTopology E U hU
    ∃ J' : ℝ → SmoothAlmostComplexStructure I' X, ContinuousOn J' (Icc (-1) 1) ∧ J' 0 = J ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, σ.Compatible (J' t) ∧
        (∀ y ∉ V, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
        (∀ y ∈ range T.toSmoothEmbedding, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
        ∃ T' : NormallyFramedTorus (J' t) hW, T'.lattice = T.lattice ∧
          range T'.toSmoothEmbedding = range T.toSmoothEmbedding ∧
          (∀ z : ℂ, torusLinearCoeff T'.normalOperator z = torusLinearCoeff T.normalOperator z) ∧
          ∀ z : ℂ, torusConjCoeff T'.normalOperator z = torusConjCoeff T.normalOperator z + t := by
  obtain ⟨J', hJ'c, hJ'0, hJ'⟩ :=
    T.toSmoothEmbedding.exists_continuousOn_compatible_torusCoeff_eq_add (P := ℂ) J (by simp)
      (by simp [hW]) _ E U hU hcover h₀ T.isPseudoholomorphic hV hTV
      (contMDiff_const (c := (0 : ℂ))) (contMDiff_const (c := (1 : ℂ))) T.frame_ne_zero
      T.contMDiff_frame
  refine ⟨J', hJ'c, hJ'0, fun t ht ↦ ?_⟩
  obtain ⟨hσ, hJV, hval, hJt, e', he', hf', hes', -, hν, hμ⟩ := hJ' t ht
  refine ⟨hσ, hJV, forall_mem_range.2 hval, ⟨T.lattice, T.toSmoothEmbedding, hf', e', he', hes'⟩,
    rfl, rfl, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hν z).trans ((congrArg (_ + ·) (smul_zero t)).trans (add_zero _))
  · rw [normalOperator_def, normalOperator_def]
    exact (congrFun hμ z).trans (congrArg (_ + ·) (Complex.real_smul.trans (mul_one _)))

end NormallyFramedTorus

end TauCeti
