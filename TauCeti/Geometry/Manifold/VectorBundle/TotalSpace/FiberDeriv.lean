/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv.Family
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Hom

/-!
# The derivative along the fibres of a map out of a vector bundle

For a map `e` from the total space of a vector bundle `E → B` to a manifold `X`, the
**fibre derivative** at `x ∈ E_b` is the derivative of the restriction `y ↦ e(b, y)` of `e` to the
fibre `E_b` (`TauCeti.fiberDeriv`). Where `e` is differentiable it is the differential of `e`
composed with the differential of the inclusion of the fibre
(`MDifferentiableAt.fiberDeriv_eq_mfderiv_comp`).

Read in trivializations of `E` and of the tangent bundle of `X`, the fibre derivative of a `C^n` map
is `C^m` when `m + 1 ≤ n` (`TauCeti.contMDiffAt_inCoordinates_fiberDeriv`), so its invertibility is
an open condition on the total space (`ContMDiffAt.eventually_isInvertible_fiberDeriv`). Similarly,
the derivatives of the restrictions `a ↦ e(b, a • v)` of a `C¹` map to the lines in the fibres are
jointly continuous in `v` and `a` (`ContMDiffOn.continuousOn_mk_mfderiv_smul`). The lines may be
lines over a normed algebra over the base field, for instance the complex lines in the fibres of a
complex vector bundle on a real manifold.

Along the zero section, the fibre derivative is the vertical part of the differential
(`MDifferentiableAt.mfderiv_zeroSectionTangentEquiv_symm`). Hence the differential
of a map at a zero vector is injective if its horizontal and fibre derivatives are independent
(`MDifferentiableAt.injective_mfderiv_zeroSection_of_fiberDeriv`).

## Main definitions

* `TauCeti.fiberDeriv`: the derivative of a map from the total space of a vector bundle along the
  fibres.

## Main results

* `MDifferentiableAt.comp_totalSpaceMk`: differentiability on the total space gives
  differentiability along the fibres.
* `MDifferentiableAt.hasMFDerivAt_fiberDeriv`, `HasMFDerivAt.fiberDeriv_eq`: the fibre derivative is
  the derivative of the restriction to a fibre.
* `MDifferentiableAt.fiberDeriv_eq_mfderiv_comp`: the fibre derivative by the chain rule.
* `MDifferentiableAt.mfderiv_smul_apply_eq_fiberDeriv`: the derivative along a line in a fibre.
* `TauCeti.contMDiffAt_inCoordinates_fiberDeriv`: regularity of the fibre derivative in
  coordinates.
* `ContMDiffAt.eventually_isInvertible_fiberDeriv`: invertibility of the fibre derivative of a `C¹`
  map is an open condition on the total space.
* `ContMDiffOn.continuousOn_mk_mfderiv_smul`: the derivatives along the lines in the fibres of a
  `C¹` map on the total space are jointly continuous.
* `MDifferentiableAt.mfderiv_zeroSectionTangentEquiv_symm`: the differential at a zero vector is the
  sum of the derivative along the zero section and the fibre derivative.
* `MDifferentiableAt.injective_mfderiv_zeroSection_of_fiberDeriv`: a criterion for the injectivity
  of a differential at a zero vector.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
-/

public noncomputable section

open Bundle Set Function Filter
open scoped Topology Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B F : Type*} {E : B → Type*}
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace 𝕜 (E b)]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

namespace TauCeti

variable (IX) in
/-- The derivative at `x ∈ E_b` of the restriction to the fibre `E_b` of a map `e` from the total
space of a vector bundle to a manifold. -/
def fiberDeriv (e : TotalSpace F E → X) (b : B) (x : E b) :
    E b →L[𝕜] TangentSpace IX (e ⟨b, x⟩) :=
  mfderiv 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) x

/-- The fibre derivative is the manifold derivative of the restriction to a fibre. -/
theorem fiberDeriv_def (e : TotalSpace F E → X) (b : B) (x : E b) :
    fiberDeriv IX e b x = mfderiv 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) x :=
  (rfl)

/-- Where the restriction of `e` to the fibre `E_b` is not differentiable, the fibre derivative is
the junk value `0`. -/
theorem fiberDeriv_zero_of_not_mdifferentiableAt {e : TotalSpace F E → X} {b : B} {x : E b}
    (h : ¬MDifferentiableAt 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) x) :
    fiberDeriv IX e b x = 0 :=
  mfderiv_zero_of_not_mdifferentiableAt h

end TauCeti

open TauCeti

/-- Where the restriction of `e` to the fibre `E_b` is differentiable at `x`, its derivative is the
fibre derivative. -/
theorem MDifferentiableAt.hasMFDerivAt_fiberDeriv {e : TotalSpace F E → X} {b : B} {x : E b}
    (h : MDifferentiableAt 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) x) :
    HasMFDerivAt 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) x (fiberDeriv IX e b x) :=
  h.hasMFDerivAt

/-- A derivative of the restriction of `e` to the fibre `E_b` is the fibre derivative. -/
theorem HasMFDerivAt.fiberDeriv_eq {e : TotalSpace F E → X} {b : B} {x : E b}
    {f' : E b →L[𝕜] TangentSpace IX (e ⟨b, x⟩)}
    (h : HasMFDerivAt 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) x f') :
    fiberDeriv IX e b x = f' :=
  h.mfderiv

/-- **The derivative along a line in a fibre.** Let the fibres of `E` be normed spaces over a normed
`𝕜`-algebra `𝕜'`, for instance a complex vector bundle viewed as a real one. Where the restriction
of `e` to the fibre `E_b` is differentiable at `y = z • s`, the derivative at `z` of the map
`a ↦ e(b, a • s)` from `𝕜'` sends `a` to the fibre derivative of `e` at `y`, applied to `a • s`. -/
theorem MDifferentiableAt.mfderiv_smul_apply_eq_fiberDeriv {𝕜' : Type*} [NormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [∀ b, NormedSpace 𝕜' (E b)] [∀ b, IsScalarTower 𝕜 𝕜' (E b)]
    {e : TotalSpace F E → X} {b : B} {s y : E b} {z : 𝕜'} (hy : z • s = y)
    (he : MDifferentiableAt 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) y) (a : 𝕜') :
    (mfderiv 𝓘(𝕜, 𝕜') IX (fun a : 𝕜' ↦ e ⟨b, a • s⟩) z a : EX) =
      fiberDeriv IX e b y (a • s) := by
  subst hy
  let A : 𝕜' →L[𝕜] E b := (ContinuousLinearMap.toSpanSingleton 𝕜' s).restrictScalars 𝕜
  have hA : HasMFDerivAt 𝓘(𝕜, 𝕜') 𝓘(𝕜, E b) (fun a : 𝕜' ↦ a • s) z A :=
    A.hasFDerivAt.hasMFDerivAt
  -- `A a` is `a • s` by definition, and both sides lie in the model space `EX`.
  exact DFunLike.congr_fun (he.hasMFDerivAt_fiberDeriv.comp z hA).mfderiv a

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 EB H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

section Differential

/-- A map from the total space of a vector bundle that is differentiable at a vector `x ∈ E_b` is
differentiable at `x` along the fibre `E_b`. -/
theorem MDifferentiableAt.comp_totalSpaceMk {e : TotalSpace F E → X} {b : B} {x : E b}
    (he : MDifferentiableAt (I.prod 𝓘(𝕜, F)) IX e ⟨b, x⟩) :
    MDifferentiableAt 𝓘(𝕜, E b) IX (fun y : E b ↦ e ⟨b, y⟩) x :=
  he.comp x ((Manifold.contMDiff_totalSpaceMk (IB := I) (n := 1) (F := F) b).mdifferentiable
    one_ne_zero x)

/-- **The chain rule for the fibre derivative.** Where `e` is differentiable, its fibre derivative
is its differential composed with the differential of the inclusion of the fibre. -/
theorem MDifferentiableAt.fiberDeriv_eq_mfderiv_comp {e : TotalSpace F E → X} {b : B} {x : E b}
    (he : MDifferentiableAt (I.prod 𝓘(𝕜, F)) IX e ⟨b, x⟩) :
    fiberDeriv IX e b x = (mfderiv (I.prod 𝓘(𝕜, F)) IX e ⟨b, x⟩).comp
      (mfderiv 𝓘(𝕜, E b) (I.prod 𝓘(𝕜, F)) (TotalSpace.mk b) x) :=
  mfderiv_comp x he
    ((Manifold.contMDiff_totalSpaceMk (n := 1) (F := F) b).mdifferentiable one_ne_zero x)

end Differential

section Regularity

namespace TauCeti

omit [VectorBundle 𝕜 F E] in
/-- In the fibre coordinate `y` of a linear trivialization `T`, the derivative of
`y ↦ e(b, T.symm b y)` is the fibre derivative of `e` composed with `T.symmL`. -/
private theorem mfderiv_comp_symm_eq_fiberDeriv_comp_symmL (T : Trivialization F (π F E))
    [T.IsLinear 𝕜] {e : TotalSpace F E → X} {b : B} (hb : b ∈ T.baseSet) {y : F}
    (he : MDifferentiableAt 𝓘(𝕜, E b) IX (fun x : E b ↦ e ⟨b, x⟩) (T.symm b y)) :
    mfderiv 𝓘(𝕜, F) IX (fun y : F ↦ e ⟨b, T.symm b y⟩) y =
      fiberDeriv IX e b (T.symm b y) ∘L T.symmL 𝕜 b := by
  have hS : ⇑(T.symmL 𝕜 b) = T.symm b := funext (T.symmL_apply (R := 𝕜) hb)
  have hT := (T.symmL 𝕜 b).hasFDerivAt (x := y)
  rw [hS] at hT
  exact (he.hasMFDerivAt.comp y hT.hasMFDerivAt).mfderiv

variable [IsManifold IX 1 X]

/-- **The fibre derivative in coordinates.** Read in the preferred trivializations of `E` and of the
tangent bundle of `X` at a vector `v₀`, the derivative along the fibres of a map `e` that is `C^n`
at `v₀` is `C^m` there, when `m + 1 ≤ n`. -/
theorem contMDiffAt_inCoordinates_fiberDeriv {m n : ℕ∞ω} [IsManifold I n B]
    [ContMDiffVectorBundle n F E I] {e : TotalSpace F E → X} {v₀ : TotalSpace F E}
    (hmn : m + 1 ≤ n) (he : ContMDiffAt (I.prod 𝓘(𝕜, F)) IX n e v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, F →L[𝕜] EX) m
      (fun v : TotalSpace F E ↦ ContinuousLinearMap.inCoordinates F E EX (TangentSpace IX)
        v₀.proj v.proj (e v₀) (e v) (fiberDeriv IX e v.proj v.snd)) v₀ := by
  set T := trivializationAt F E v₀.proj
  have hb : v₀.proj ∈ T.baseSet := mem_baseSet_trivializationAt F E v₀.proj
  have h1 : 1 ≤ n := le_add_self.trans hmn
  have : IsManifold I 1 B := .of_le h1
  have : ContMDiffVectorBundle 1 F E I := .of_le h1
  have hv (v : TotalSpace F E) (hv : v.proj ∈ T.baseSet) : T.symm v.proj (T v).2 = v.snd :=
    T.symm_apply_apply_mk hv v.snd
  -- in the fibre coordinate `y`, the map is `(v, y) ↦ e (v.proj, T.symm y)`, with parameter `v`
  have hsnd : ContMDiffAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n (fun v : TotalSpace F E ↦ (T v).2) v₀ :=
    (T.contMDiffAt (T.mem_source.2 hb)).snd
  have hf : ContMDiffAt ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, F)) IX n
      (uncurry fun (v : TotalSpace F E) (y : F) ↦ e ⟨v.proj, T.symm v.proj y⟩)
      (v₀, (T v₀).2) := by
    refine ContMDiffAt.comp_of_eq (y := v₀) he ?_ (congrArg (TotalSpace.mk v₀.proj) (hv v₀ hb))
    exact T.contMDiffAt_of_eventuallyEq_mk_symm
      ((contMDiffAt_proj E).comp (v₀, (T v₀).2) contMDiffAt_fst) hb contMDiffAt_snd
      (.of_forall fun _ ↦ rfl)
  refine (ContMDiffAt.mfderiv _ _ hf (hsnd.of_le (le_self_add.trans hmn)) hmn
    ).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.eventually_mem
    (T.open_baseSet.mem_nhds hb), (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (he.of_le h1)] with v hvb hev
  -- compare the two derivatives at `v = (b, T.symm y)` by the chain rule for `T.symm`
  obtain ⟨b, x⟩ := v
  have hx := hv _ hvb
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  dsimp only at hx hvb ⊢
  generalize (T ⟨b, x⟩).2 = y at hx ⊢
  subst hx
  have hd := mfderiv_comp_symm_eq_fiberDeriv_comp_symmL T hvb
    (hev.mdifferentiableAt one_ne_zero).comp_totalSpaceMk
  -- the trivializations at `v₀` and at `⟨v₀.proj, T.symm v₀.proj (T v₀).2⟩` are the same, but the
  -- two points are only propositionally equal
  have h0 : (⟨v₀.proj, T.symm v₀.proj (T v₀).2⟩ : TotalSpace F E) = v₀ :=
    congrArg (TotalSpace.mk v₀.proj) (hv v₀ hb)
  have hC : (trivializationAt EX (TangentSpace IX) (e ⟨v₀.proj, T.symm v₀.proj (T v₀).2⟩)
      ).continuousLinearMapAt 𝕜 (e ⟨b, T.symm b y⟩) =
        (trivializationAt EX (TangentSpace IX) (e v₀)).continuousLinearMapAt 𝕜
          (e ⟨b, T.symm b y⟩) := by rw [h0]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  -- the tangent space of the model space `F` at `y` is `F` itself, read in its trivial chart
  have hw : (trivializationAt F (TangentSpace 𝓘(𝕜, F)) (T v₀).2).symmL 𝕜 y w = w :=
    DFunLike.congr_fun (TangentBundle.symmL_model_space (𝕜 := 𝕜) (T v₀).2 y) w
  refine .trans ?_ (DFunLike.congr_fun hC _).symm
  refine congrArg ((trivializationAt EX (TangentSpace IX) (e v₀)).continuousLinearMapAt 𝕜
    (e ⟨b, T.symm b y⟩)) ?_
  exact (DFunLike.congr_fun hd w).symm.trans
    (congrArg (mfderiv 𝓘(𝕜, F) IX (fun y : F ↦ e ⟨b, T.symm b y⟩) y) hw.symm)

end TauCeti

/-- If the fibre derivative of `e` is invertible at `v₀` and `e` is `C¹` there, then the fibre
derivative is invertible at all vectors near `v₀`, also those over other base points. -/
theorem ContMDiffAt.eventually_isInvertible_fiberDeriv [IsManifold IX 1 X] [CompleteSpace F]
    [IsManifold I 1 B] [ContMDiffVectorBundle 1 F E I] {e : TotalSpace F E → X}
    {v₀ : TotalSpace F E} (he : ContMDiffAt (I.prod 𝓘(𝕜, F)) IX 1 e v₀)
    (hinv : (fiberDeriv IX e v₀.proj v₀.snd).IsInvertible) :
    ∀ᶠ v in 𝓝 v₀, (fiberDeriv IX e v.proj v.snd).IsInvertible :=
  (contMDiffAt_inCoordinates_fiberDeriv (m := 0) (by simp) he).continuousAt
    |>.eventually_isInvertible_of_inCoordinates (FiberBundle.continuous_proj F E).continuousAt
      he.continuousAt hinv

end Regularity

section FiberLine

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, Module 𝕜' (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle 𝕜' F V]
  [IsManifold IX 1 X] [IsManifold I 1 B] [ContMDiffVectorBundle 1 F V I]

/-- **The derivatives along lines in the fibres are jointly continuous.** Let `Ψ` be a map from the
total space of a vector bundle to a manifold, `C¹` on an open set `D`. The tangent vector
`d/da Ψ(b, a • v)` in a fixed direction `ξ`, as a point of the tangent bundle, depends continuously
on `v ∈ V_b` and `a` as long as `a • v ∈ D`. -/
theorem ContMDiffOn.continuousOn_mk_mfderiv_smul {Ψ : TotalSpace F V → X}
    {D : Set (TotalSpace F V)} (hΨ : ContMDiffOn (I.prod 𝓘(𝕜, F)) IX 1 Ψ D) (hD : IsOpen D)
    (ξ : 𝕜') :
    ContinuousOn (fun p : TotalSpace F V × 𝕜' ↦
      (⟨Ψ ⟨p.1.proj, p.2 • p.1.snd⟩,
        mfderiv 𝓘(𝕜, 𝕜') IX (fun a : 𝕜' ↦ Ψ ⟨p.1.proj, a • p.1.snd⟩) p.2 ξ⟩ :
          TangentBundle IX X)) {p | (⟨p.1.proj, p.2 • p.1.snd⟩ : TotalSpace F V) ∈ D} := by
  intro p hp
  have hm : ContMDiff ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, 𝕜')) (I.prod 𝓘(𝕜, F)) 1
      (fun p : TotalSpace F V × 𝕜' ↦ (⟨p.1.proj, p.2 • p.1.snd⟩ : TotalSpace F V)) :=
    contMDiff_snd.smul_totalSpace contMDiff_fst
  -- The constant direction `ξ` is a continuous tangent field along `p ↦ p.2`.
  have hξ : ContMDiff ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, 𝕜')) 𝓘(𝕜, 𝕜').tangent 0
      (fun q : TotalSpace F V × 𝕜' ↦ (⟨q.2, ξ⟩ : TangentBundle 𝓘(𝕜, 𝕜') 𝕜')) :=
    contMDiff_zero_iff.2 ((tangentBundleModelSpaceHomeomorph 𝓘(𝕜, 𝕜')).symm.continuous.comp
      (continuous_snd.prodMk continuous_const))
  exact (ContMDiffAt.mfderiv_right_apply_sectionAlong
    (f := fun v a ↦ Ψ ⟨v.proj, a • v.snd⟩) (t := fun _ ↦ ξ) (m := 1)
    ((hΨ.contMDiffAt (hD.mem_nhds hp)).comp p hm.contMDiffAt) contMDiffAt_fst hξ.contMDiffAt
    (by simp)).continuousAt.continuousWithinAt

end FiberLine

/-- **The differential of a map at a zero vector.** At the zero vector over `b`, whose tangent space
splits as `T_b B × E_b`, the differential of a map `g` from the total space of a vector bundle sends
`(u, v)` to the derivative at `b` of the restriction `b' ↦ g(b', 0)` of `g` to the zero section,
applied to `u`, plus the fibre derivative of `g` at `0_b`, applied to `v`. -/
theorem MDifferentiableAt.mfderiv_zeroSectionTangentEquiv_symm {g : TotalSpace F E → X}
    {b : B} (hg : MDifferentiableAt (I.prod 𝓘(𝕜, F)) IX g (zeroSection F E b))
    (u : TangentSpace I b) (v : E b) :
    (mfderiv (I.prod 𝓘(𝕜, F)) IX g (zeroSection F E b)
        ((Bundle.zeroSectionTangentEquiv (I := I) b).symm (u, v)) : EX) =
      mfderiv I IX (fun b ↦ g ⟨b, 0⟩) b u + fiberDeriv IX g b 0 v := by
  have h1 := mfderiv_comp_apply b hg (mdifferentiableAt_zeroSection 𝕜 E) u
  have h2 := DFunLike.congr_fun (hg.fiberDeriv_eq_mfderiv_comp (b := b) (x := 0)) v
  rw [Bundle.zeroSectionTangentEquiv_symm_eq, map_add,
    Bundle.zeroSectionTangentEquiv_symm_inr_eq_mfderiv_totalSpaceMk]
  -- all tangent spaces of `X` are the model space `EX`, in which the two terms are added; their
  -- base points `g (zeroSection F E b)` and `g ⟨b, 0⟩` are only definitionally equal
  exact (congrArg₂ (fun x y : EX ↦ x + y) h1 h2).symm

/-- **Injectivity of a differential at a zero vector.** The differential at the zero vector over `b`
of a map `g` from the total space of a vector bundle is injective if its values on the tangent
vectors of the zero section and on the fibre are independent: the derivative at `b` of the
restriction `b' ↦ g(b', 0)` of `g` to the zero section and the fibre derivative of `g` at `0_b`
have only the trivial relation. -/
theorem MDifferentiableAt.injective_mfderiv_zeroSection_of_fiberDeriv {g : TotalSpace F E → X}
    {b : B} (hg : MDifferentiableAt (I.prod 𝓘(𝕜, F)) IX g (zeroSection F E b))
    (h : ∀ (u : TangentSpace I b) (v : E b),
      mfderiv I IX (fun b ↦ g ⟨b, 0⟩) b u + fiberDeriv IX g b 0 v = 0 → u = 0 ∧ v = 0) :
    Injective (mfderiv (I.prod 𝓘(𝕜, F)) IX g (zeroSection F E b)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := (Bundle.zeroSectionTangentEquiv (I := I) b).symm.surjective w
  obtain ⟨rfl, rfl⟩ := h u v ((hg.mfderiv_zeroSectionTangentEquiv_symm u v).symm.trans hw)
  exact map_zero _
