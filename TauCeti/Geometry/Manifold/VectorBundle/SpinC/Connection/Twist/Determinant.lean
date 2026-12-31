/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Uniqueness
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap

/-!
# The rotation and determinant parts of a twisted `Spinᶜ` connection

Let `s` be a smooth `Spinᶜ` structure with principal bundle `P`, `L` a smooth principal
`U(1)`-bundle, and `C ⊗ a` the connection form on the twist `s.twist L` given by connection forms
`C` on `P` and `a` on `L` (`TauCeti.SpinCStructure.twistConnectionForm`). A `Spinᶜ` connection is
determined by its rotation and determinant parts (`TauCeti.SpinCStructure.eq_connectionForm_iff`).
This file computes those of the twist, from `μ (g, w) = g [1, w]`.

* **Rotation part.** The central circle rotates by the identity, `π (g [1, w]) = π g`. So if the
  rotation part of `C` is a connection `A` on the orthonormal frame bundle, such as the
  Levi-Civita connection, so is that of `C ⊗ a`:
  `TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_twist_eq_mapCoeff_twistConnectionForm`.
* **Determinant part.** Since `det (g [1, w]) = det g · w²`, the determinant part of `C ⊗ a` is
  that of `C` plus `2 a`, on the fibre product `P ×_B L`
  (`TauCeti.SpinCStructure.mapCoeff_det_mpullback_twistConnectionForm`).

Hence for the `Spinᶜ` connection form `C` of `A` and of a connection `A'` on the determinant circle
bundle of `s`, the twisted form `C ⊗ a` is the `Spinᶜ` connection form of `s.twist L` for the same
`A` and the connection `A' + 2 a` on its determinant circle bundle
(`TauCeti.SpinCStructure.twistConnectionForm_connectionForm`,
`TauCeti.SpinCStructure.mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm`).
The bundles differ, so `A' + 2 a` is an identity between pullbacks to `P ×_B L`. In Seiberg–Witten
theory it says that a connection `a` on the Hermitian line `E = L ×_{U(1)} ℂ` has charge two on the
determinant line `L(s) ⊗ E²`.

For fixed `A` and `A'`, translating `a` by a one-form `b` on the base translates `A' + 2 a` by
`2 b`, so `a ↦ A' + 2 a` is a bijection from the connections on `L` to those on the determinant
circle bundle of the twist, both spaces being affine over the one-forms on the base.

## Main results

* `TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_twist_eq_mapCoeff_twistConnectionForm`:
  twisting does not change the rotation part.
* `TauCeti.SpinCStructure.mpullback_mpullback_detConnectionForm_twistConnectionForm`: twisting by
  `a` adds `2 a` to the determinant connection.
* `TauCeti.SpinCStructure.twistConnectionForm_connectionForm`: the twist of a `Spinᶜ` connection
  form is the `Spinᶜ` connection form with the same frame connection.
* `TauCeti.SpinCStructure.mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm`:
  its determinant connection is `A' + 2 a`.
* `TauCeti.SpinCStructure.detConnectionForm_twistConnectionForm_add_mpullback_proj`: translation of
  the connection on `L`.
* `TauCeti.SpinCStructure.existsUnique_detConnectionForm_twistConnectionForm_eq`: every connection
  on the determinant circle bundle of the twist is `A' + 2 a` for a unique `a`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold TensorProduct

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hpos(" n ")" =>
  QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The structure group `Spinᶜ(n)`. -/
local notation "SpinC(" n ")" => spinCGroup (realCliffordForm n 0) hpos(n)

/-- The model of the Lie algebra of `Spinᶜ(n)`. -/
local notation "SpinCLieModel(" n ")" => realSpinLieModel n × EuclideanSpace ℝ (Fin 1)

/-- Multiplication by the central circle, `μ (a, w) = a [1, w]`. -/
local notation "μ(" n ")" => mulCircle (realCliffordForm n 0) hpos(n)

/-- The rotation part `π : Spinᶜ(n) → SO(n) ⊆ O(n)`, along which the frame map of a `Spinᶜ`
structure is equivariant. -/
local notation "rot(" n ")" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal n) (realToSpecialOrthogonalRange n hpos(n)))

/-- The canonical map `p ↦ [p, 1]` from the principal bundle of a `Spinᶜ` structure to its
determinant circle bundle. -/
local notation "detInl(" n ")" =>
  fun b p ↦ Extend.inl (ContinuousMonoidHom.toMonoidHom (detContinuousMonoidHom
    (realCliffordForm n 0) hpos(n))) (ContinuousMonoidHom.continuous_toFun
      (detContinuousMonoidHom (realCliffordForm n 0) hpos(n))) (b := b) p

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ b, TopologicalSpace (L b)]
  [FiberBundle Circle L] [∀ b, MulAction Circleᵐᵒᵖ (L b)] [PrincipalBundle Circle L]
  {n : ℕ} [NeZero n] {s : SpinCStructure F E n}

variable [ContMDiffFiberBundle ∞ SpinC(n) s.P IB IC(n)]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]
-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B]
  {C : SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace SpinC(n) s.P) SpinCLieModel(n) 1}
  {a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}
  [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  (hC : IsConnectionForm C) (ha : IsConnectionForm a)
include hC ha

/-- **The determinant part of the twisted connection form** on `P ×_B L` is
`pr₁^* (d det ∘ C) + 2 pr₂^* a`, since `det (g [1, w]) = det g · w²`. -/
theorem mapCoeff_det_mpullback_twistConnectionForm :
    SmoothForm.mapCoeff (F := SpinCLieModel(n)) (G := EuclideanSpace ℝ (Fin 1))
        ((det _ hpos(n)).groupLieAlgebraMap IC(n) (𝓡 1))
        (SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_twistInl (s.twistConnectionForm C a)) =
      SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst
          (SmoothForm.mapCoeff (F := SpinCLieModel(n)) (G := EuclideanSpace ℝ (Fin 1))
            ((det _ hpos(n)).groupLieAlgebraMap IC(n) (𝓡 1)) C) +
        (2 : ℝ) • SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd a := by
  -- At a value `ζ` of `(C, a)` this is `d det (dμ ζ) = d det ζ₁ + 2 ζ₂`.
  have h (ζ : GroupLieAlgebra (IC(n).prod (𝓡 1)) (SpinC(n) × Circle)) :
      (det _ hpos(n)).groupLieAlgebraMap IC(n) (𝓡 1)
          (μ(n).groupLieAlgebraMap (IC(n).prod (𝓡 1)) IC(n) ζ) =
        (det _ hpos(n)).groupLieAlgebraMap IC(n) (𝓡 1) ζ.1 +
          ((2 : ℝ) • ContinuousLinearMap.id ℝ (GroupLieAlgebra (𝓡 1) Circle)) ζ.2 := by
    rw [groupLieAlgebraMap_det_groupLieAlgebraMap_mulCircle, MonoidHom.groupLieAlgebraMap_fst,
      MonoidHom.groupLieAlgebraMap_snd]
    -- Both sides are `d det ζ.1 + 2 • ζ.2`, by the definitions of the linear projections and of
    -- `2 • id`. The `_apply` lemmas for these maps do not rewrite here: the projections act on
    -- `GroupLieAlgebra IC(n) SpinC(n) × GroupLieAlgebra (𝓡 1) Circle`, while `ζ.1` and `ζ.2` are
    -- typed in the model spaces, which are the same only by definition of `GroupLieAlgebra`.
    rfl
  rw [mpullback_twistConnectionForm hC ha]
  refine (SmoothForm.mapCoeff_mapCoeff _ _ _).trans ((FiberProd.mapCoeff_prodForm C a
    (N₁ := (det _ hpos(n)).groupLieAlgebraMap IC(n) (𝓡 1))
    (N₂ := (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    fun ξ η ↦ h (ξ, η)).trans ?_)
  rw [SmoothForm.mapCoeff_smul_left, SmoothForm.mapCoeff_id, LinearMap.smul_apply,
    LinearMap.id_apply, _root_.map_smul]

/-- **The determinant connection of the twist**: the determinant connection of the twisted
connection form `C ⊗ a`, on the determinant circle bundle of `s.twist L`, pulls back to `P ×_B L`
along `(p, q) ↦ [[(p, q), 1], 1]` as `pr₁^* (d det ∘ C) + 2 pr₂^* a`, the determinant part of `C`
plus twice the connection `a`. -/
theorem mpullback_mpullback_detConnectionForm_twistConnectionForm :
    SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_twistInl (SmoothForm.mpullback _
        (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n hpos(n))
        ((s.twist L).detConnectionForm (s.twistConnectionForm C a))) =
      SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst
          (SmoothForm.mapCoeff (F := SpinCLieModel(n)) (G := EuclideanSpace ℝ (Fin 1))
            ((det _ hpos(n)).groupLieAlgebraMap IC(n) (𝓡 1)) C) +
        (2 : ℝ) • SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd a := by
  rw [mpullback_detConnectionForm (isConnectionForm_twistConnectionForm hC ha)]
  exact (SmoothForm.mpullback_mapCoeff _ _ _ _).trans
    (mapCoeff_det_mpullback_twistConnectionForm hC ha)

/-! ### The rotation part, and the `Spinᶜ` connection form of the twist -/

section Rotation

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := SpinC(n)) (F' := EuclideanOrthogonal(n)) s.frameFiber))
  {A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1}

/-- **Twisting does not change the rotation part of a connection.** If the rotation part `dπ ∘ C`
of a connection form `C` on `P` is the pullback of a connection form `A` on the orthonormal frame
bundle along the frame map of `s`, then the rotation part of the twisted connection form is the
pullback of `A` along the frame map of `s.twist L`. -/
theorem mpullback_fiberwiseMap_frameFiber_twist_eq_mapCoeff_twistConnectionForm
    (hA : IsConnectionForm A)
    (h : SmoothForm.mpullback _ hs A =
      SmoothForm.mapCoeff (F := SpinCLieModel(n)) (G := OrthogonalLieAlgebra(n))
        (rot(n).groupLieAlgebraMap IC(n) IO(n)) C) :
    SmoothForm.mpullback _ (contMDiff_fiberwiseMap_frameFiber_twist L hs) A =
      SmoothForm.mapCoeff (F := SpinCLieModel(n)) (G := OrthogonalLieAlgebra(n))
        (rot(n).groupLieAlgebraMap IC(n) IO(n)) (s.twistConnectionForm C a) := by
  have hrot := contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange
    n hpos(n)
  have htw := contMDiff_fiberwiseMap_frameFiber_twist L hs
  have hprod := hC.prodForm ha
  -- `f_tw ∘ j = f ∘ pr₁` for the frame maps `f`, `f_tw` and `j (p, q) = [(p, q), 1]`.
  have hj := s.fiberwiseMap_frameFiber_twist_comp_twistInl L
  have hjs := contMDiff_fiberwiseMap_frameFiber_twist_comp_twistInl L hs
  -- `dπ ∘ dμ = dπ ∘ d pr₁`, so on `P ×_B L` both sides pull back to `pr₁^* (dπ ∘ C)`.
  have hd (ζ : GroupLieAlgebra (IC(n).prod (𝓡 1)) (SpinC(n) × Circle)) :
      rot(n).groupLieAlgebraMap IC(n) IO(n) ζ.1 =
        (rot(n).comp μ(n)).groupLieAlgebraMap (IC(n).prod (𝓡 1)) IO(n) ζ := by
    rw [MonoidHom.groupLieAlgebraMap_comp _ _ (hrot.mdifferentiableAt (by simp))
        ((contMDiff_realMulCircle n _).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,
      groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_mulCircle_apply,
      MonoidHom.groupLieAlgebraMap_fst]
    -- `(dπ ∘ fst) ζ` is `dπ ζ.1` by the definitions of composition and of the linear projection.
    rfl
  have hpull : SmoothForm.mpullback _ hjs A =
      SmoothForm.mapCoeff (F := SpinCLieModel(n) × EuclideanSpace ℝ (Fin 1))
        (G := OrthogonalLieAlgebra(n))
        ((rot(n).comp μ(n)).groupLieAlgebraMap (IC(n).prod (𝓡 1)) IO(n))
        (FiberProd.prodForm C a) := by
    rw [SmoothForm.mpullback_congr hjs (hs.comp FiberProd.contMDiff_fiberwiseMap_fst) hj,
      ← SmoothForm.mpullback_mpullback _ _ FiberProd.contMDiff_fiberwiseMap_fst hs, h]
    refine (SmoothForm.mpullback_mapCoeff _ _ _ _).trans ?_
    rw [← FiberProd.mapCoeff_fst_prodForm C a]
    exact SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff hd _
  -- `A` is therefore the pushforward of `(C, a)` along `f_tw ∘ j`, that is, of the twisted form
  -- along `f_tw`.
  have hA' : A = pushforwardForm IC(n) IO(n) (s.twist L).frameFiber htw rot(n)
      (s.twistConnectionForm C a) := by
    rw [twistConnectionForm_def]
    exact (hprod.eq_pushforwardForm (hrot.comp (contMDiff_realMulCircle n _))
      (fun b z g ↦ by
        rw [Function.comp_apply, twistInl_op_smul]
        exact (s.twist L).frameFiber_op_smul b _ _) hA hpull).trans
      (hprod.pushforwardForm_comp (contMDiff_realMulCircle n _) s.twistInl_op_smul htw hrot
        (s.twist L).frameFiber_op_smul hjs)
  have hf := IsConnectionForm.mpullback_pushforwardForm (IH := IO(n)) (hf := htw)
    (isConnectionForm_twistConnectionForm hC ha) hrot (s.twist L).frameFiber_op_smul
  rwa [← hA'] at hf

omit hC in
/-- **The twist of a `Spinᶜ` connection form is a `Spinᶜ` connection form.** Twisting the `Spinᶜ`
connection form of `A` and `A'` by a connection form `a` on `L` gives the `Spinᶜ` connection form
of `s.twist L` for the same connection `A` on the orthonormal frames and for the determinant
connection of the twisted form on the determinant circle bundle of the twist, which is `A' + 2 a`
(`TauCeti.SpinCStructure.mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm`).
-/
theorem twistConnectionForm_connectionForm
    {A' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    s.twistConnectionForm (s.connectionForm hs A A') a =
      (s.twist L).connectionForm (contMDiff_fiberwiseMap_frameFiber_twist L hs) A
        ((s.twist L).detConnectionForm (s.twistConnectionForm (s.connectionForm hs A A') a)) :=
  have hω := s.isConnectionForm_connectionForm hs A A' hA hA'
  (eq_connectionForm_iff _ _ _ _).2
    ⟨mpullback_fiberwiseMap_frameFiber_twist_eq_mapCoeff_twistConnectionForm hω ha hs hA
      (s.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm hs A A'),
    mpullback_detConnectionForm (isConnectionForm_twistConnectionForm hω ha)⟩

omit hC in
/-- **The determinant connection of the twist is `A' + 2 a`.** For the `Spinᶜ` connection form of
`A` and `A'`, twisted by `a`, the induced connection on the determinant circle bundle of `s.twist L`
pulls back to `P ×_B L` as `pr₁^* ι^* A' + 2 pr₂^* a`, with `ι : p ↦ [p, 1]` the canonical map from
`P` to the determinant circle bundle of `s`. -/
theorem mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm
    {A' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_twistInl (SmoothForm.mpullback _
        (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n hpos(n))
        ((s.twist L).detConnectionForm (s.twistConnectionForm (s.connectionForm hs A A') a))) =
      SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst (SmoothForm.mpullback _
          (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hpos(n)) A') +
        (2 : ℝ) • SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd a := by
  rw [mpullback_mpullback_detConnectionForm_twistConnectionForm
    (s.isConnectionForm_connectionForm hs A A' hA hA') ha,
    s.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm hs A A']

/-! ### Translating the connection on the line -/

section Translation

variable {A' : SmoothForm (IB.prod (𝓡 1))
  (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The determinant connection `A' + 2 a` of the twist, abbreviated in this section. -/
local notation "tw(" A ", " A' ", " a ")" => SpinCStructure.detConnectionForm
  (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs A A') a)

omit hC ha [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F E IB] [IsContMDiffRiemannianBundle IB ∞ F E]
  [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)] in
/-- Pullback along the map of fibres `(p, q) ↦ [[(p, q), 1], 1]` from `P ×_B L` to the determinant
circle bundle of the twist is pullback along `(p, q) ↦ [(p, q), 1]` after pullback along
`r ↦ [r, 1]`. -/
theorem mpullback_inl_comp_twistInl
    (η : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
      (spinCDetCircleBundle n hpos(n) (s.twist L).P)) (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := (s.twist L).P) n hpos(n)).fiberwiseMap_comp s.contMDiff_fiberwiseMap_twistInl) η =
      SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_twistInl (SmoothForm.mpullback _
        (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n hpos(n)) η) := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _
    (ManifoldTotalSpace.fiberwiseMap_comp (E' := (s.twist L).P) _ (s.twistInl L)) _

omit hC ha [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ b, MulAction Circleᵐᵒᵖ (L b)] [PrincipalBundle Circle L] [FiniteDimensional ℝ EB]
  [T2Space B] [SigmaCompactSpace B] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)] in
/-- Pullback along the map of fibres `(p, q) ↦ [p, 1]` from `P ×_B L` to the determinant circle
bundle of `s` is pullback along `(p, q) ↦ p` after pullback along `p ↦ [p, 1]`. -/
theorem mpullback_inl_comp_fst
    (η : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
      (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.P) n hpos(n)).fiberwiseMap_comp (FiberProd.contMDiff_fiberwiseMap_fst
          (G := SpinC(n)) (H := Circle) (IG := IC(n)) (IH := 𝓡 1) (P := s.P) (Q := L))) η =
      SmoothForm.mpullback _ (FiberProd.contMDiff_fiberwiseMap_fst
          (G := SpinC(n)) (H := Circle) (IG := IC(n)) (IH := 𝓡 1) (P := s.P) (Q := L))
        (SmoothForm.mpullback _
          (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hpos(n)) η) := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (ManifoldTotalSpace.fiberwiseMap_comp _ _) _

omit hC ha in
/-- **Translating the connection on the line translates the determinant connection twice.** For a
`u(1)`-valued one-form `b` on the base, `A' + 2 (a + π^* b) = (A' + 2 a) + π^* (2 b)` on the
determinant circle bundle of the twist. -/
theorem detConnectionForm_twistConnectionForm_add_mpullback_proj (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (ha : IsConnectionForm a)
    (b : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    tw(A, A', a + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle L IB (𝓡 1)) b)
      = tw(A, A', a) + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) ((2 : ℝ) • b) := by
  have hC := s.isConnectionForm_connectionForm hs A A' hA hA'
  refine (isConnectionForm_detConnectionForm (isConnectionForm_twistConnectionForm hC
    (ha.add_mpullback_proj b))).eq_of_mpullback_fiberwiseMap_eq
    ((isConnectionForm_detConnectionForm (isConnectionForm_twistConnectionForm hC
      ha)).add_mpullback_proj _)
    ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n
      hpos(n)).fiberwiseMap_comp s.contMDiff_fiberwiseMap_twistInl) ?_
  -- On `P ×_B L` both sides are `pr₁^* ι^* A' + 2 pr₂^* a + 2 π^* b`.
  rw [map_add, mpullback_fiberwiseMap_mpullback_proj, mpullback_inl_comp_twistInl,
    mpullback_inl_comp_twistInl,
    mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm
      (ha.add_mpullback_proj b) hs hA hA',
    mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm ha hs hA hA',
    map_add, mpullback_fiberwiseMap_mpullback_proj, smul_add,
    _root_.map_smul, add_assoc]

omit hC ha in
/-- **Every connection on the determinant line of the twist is `A' + 2 a` for a unique `a`.** Fix a
connection `A` on the orthonormal frames and a connection `A'` on the determinant circle bundle of
`s`. For every connection form `D` on the determinant circle bundle of `s.twist L` there is exactly
one connection form `a` on `L` such that `D` is the determinant connection of the twist by `a` of
the `Spinᶜ` connection of `A` and `A'`. -/
theorem existsUnique_detConnectionForm_twistConnectionForm_eq [IB.Boundaryless]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {D : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
      (spinCDetCircleBundle n hpos(n) (s.twist L).P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hD : IsConnectionForm D) :
    ∃! a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1,
      IsConnectionForm a ∧ tw(A, A', a) = D := by
  have hC := s.isConnectionForm_connectionForm hs A A' hA hA'
  obtain ⟨a₀, ha₀⟩ := exists_isConnectionForm (IB := IB) (IG := 𝓡 1) (G := Circle) (P := L)
  have h₀ := isConnectionForm_detConnectionForm (isConnectionForm_twistConnectionForm hC ha₀)
  obtain ⟨b, hb, huniq⟩ := h₀.existsUnique_eq_add_mpullback_proj hD
  have hb₂ : (2 : ℝ) • (2 : ℝ)⁻¹ • b = b := smul_inv_smul₀ two_ne_zero b
  refine ⟨a₀ + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle L IB (𝓡 1))
    ((2 : ℝ)⁻¹ • b), ⟨ha₀.add_mpullback_proj _, ?_⟩, fun a ⟨ha, haD⟩ ↦ ?_⟩
  · rw [detConnectionForm_twistConnectionForm_add_mpullback_proj hs hA hA' ha₀, hb₂, ← hb]
  · obtain ⟨c, rfl, -⟩ := ha₀.existsUnique_eq_add_mpullback_proj ha
    rw [detConnectionForm_twistConnectionForm_add_mpullback_proj hs hA hA' ha₀] at haD
    rw [← huniq _ haD.symm, inv_smul_smul₀ two_ne_zero]

end Translation

end Rotation

end TauCeti.SpinCStructure
