/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp

/-!
# The connection on a twisted `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ` structure on a Riemannian vector bundle `E → B` of rank `n`, with
principal `Spinᶜ(n)`-bundle `P`, and let `L` be a smooth principal `U(1)`-bundle on `B`. The twist
`s.twist L` (`TauCeti.SpinCStructure.twist`) has principal bundle `(P ×_B L) ×_μ Spinᶜ(n)`, the
extension of the fibre product along multiplication by the central circle, `μ (g, w) = g [1, w]`.

This file proves that the twist is smooth: its principal bundle is
(`TauCeti.SpinCStructure.instContMDiffFiberBundleTwist`), the canonical map
`j : P ×_B L → (s.twist L).P`, `(p, q) ↦ [(p, q), 1]` (`TauCeti.SpinCStructure.twistInl`), is, and
so is the frame map, since the frame of `[(p, q), 1]` is that of `p`
(`TauCeti.SpinCStructure.frameFiber_twist_twistInl`).

For connection forms `C` on `P` and `a` on `L`, the **twisted connection form**
(`TauCeti.SpinCStructure.twistConnectionForm`) is the pushforward along `j` of the product
connection form `(C, a)` on `P ×_B L`. It is the unique connection form on the twist with

`j^* (C ⊗ a) = dμ ∘ (C, a)`.

It is defined for every connection form `C`, not only for a lift of a frame connection and a
connection on the determinant line.

## Main definitions

* `TauCeti.SpinCStructure.twistConnectionForm`: the twisted connection form.

## Main results

* `TauCeti.SpinCStructure.instContMDiffFiberBundleTwist`,
  `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_twistInl`,
  `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist`: the principal bundle of the
  twist, the canonical map and the frame map are smooth.
* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_twistEquiv`: twisting preserves smooth
  equivalences.
* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_twistTrivialEquiv`: the equivalence
  `s ⊗ (B × U(1)) ≃ s` is smooth.
* `TauCeti.SpinCStructure.fiberwiseMap_frameFiber_twist_comp_twistInl`,
  `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist_comp_twistInl`: the frame map of
  the twist after `(p, q) ↦ [(p, q), 1]` is the frame map of `s` after `(p, q) ↦ p`, so it is
  smooth.
* `TauCeti.SpinCStructure.isConnectionForm_twistConnectionForm`,
  `TauCeti.SpinCStructure.mpullback_twistConnectionForm`,
  `TauCeti.SpinCStructure.eq_twistConnectionForm`: the twisted connection form is the unique
  connection form pulling back to `dμ ∘ (C, a)`.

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

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ b, TopologicalSpace (L b)]
  [FiberBundle Circle L] [∀ b, MulAction Circleᵐᵒᵖ (L b)] [PrincipalBundle Circle L]
  {n : ℕ} [NeZero n] (s : SpinCStructure F E n)

/-! ### The smooth structure of the twist -/

/-- The canonical map `(p, q) ↦ [(p, q), 1]` from `P ×_B L` to the twist is smooth. -/
theorem contMDiff_fiberwiseMap_twistInl :
    ContMDiff (IB.prod (IC(n).prod (𝓡 1))) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n) × Circle) (F' := SpinC(n)) (s.twistInl L)) := by
  -- `Extend.contMDiff_inl` is stated for the extension `Extend (FiberProd s.P L) μ _`, which is
  -- `(s.twist L).P`, with its bundle structure, by definition of the twist. Elaborating `h` at the
  -- extension first lets instance search find the structure of the fibre product, as for
  -- `instContMDiffFiberBundleTwist`; `exact h` then crosses this definitional equality.
  have h := Extend.contMDiff_inl (P := FiberProd s.P L) (IB := IB) (IG := IC(n).prod (𝓡 1))
    (continuous_mulCircle _ hpos(n)) (contMDiff_realMulCircle n hpos(n))
  rw [funext fun x ↦ funext (s.twistInl_def L x)]
  exact h

/-- **Twisting preserves smooth equivalences**: if the equivalences `φ : s ≃ t` of `Spinᶜ`
structures and `ψ : L ≃ L'` of principal `U(1)`-bundles are smooth, so is the equivalence of
twists `[(p, l), a] ↦ [(φ p, ψ l), a]`. -/
theorem contMDiff_fiberwiseMap_twistEquiv {s t : SpinCStructure F E n} {φ : s.Equiv t}
    {L' : B → Type} [TopologicalSpace (TotalSpace Circle L')] [∀ b, TopologicalSpace (L' b)]
    [FiberBundle Circle L'] [∀ b, MulAction Circleᵐᵒᵖ (L' b)] [PrincipalBundle Circle L']
    {ψ : PrincipalBundle.Equiv Circle L L'}
    (hφ : ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ φ.toEquiv x))
    (hψ : ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ ψ.toEquiv x)) :
    ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ (twistEquiv φ ψ).toEquiv x) := by
  -- `twistEquiv φ ψ` is the extension along `μ` of the equivalence `φ ×_B ψ` of fibre products,
  -- whose smoothness is `h`. As for `contMDiff_fiberwiseMap_twistInl`, `h` is elaborated at the
  -- extension `Extend (FiberProd s.P L) μ _`, so that instance search finds the structure of the
  -- fibre products. The definition of `twistEquiv` is not exposed, so the two equivalences are
  -- identified on representatives `[(p, l), a]` by `twistEquiv_toEquiv_mk`.
  have h := PrincipalBundle.Equiv.contMDiff_fiberwiseMap_extend (P := FiberProd s.P L)
    (P' := FiberProd t.P L') (IB := IB) (IG := IC(n).prod (𝓡 1))
    (PrincipalBundle.Equiv.contMDiff_fiberwiseMap_fiberProd (φ := φ.toPrincipalBundleEquiv) hφ hψ)
    (continuous_mulCircle _ hpos(n)) (contMDiff_realMulCircle n hpos(n))
  rw [show (fun x ↦ ⇑((twistEquiv φ ψ).toEquiv x)) = fun x ↦
      ⇑(((φ.toPrincipalBundleEquiv.fiberProd ψ).extend μ(n)
        (continuous_mulCircle _ hpos(n))).toEquiv x) from funext fun x ↦ funext fun z ↦ ?_]
  · exact h
  obtain ⟨w, a, rfl⟩ := Extend.exists_mk (P := FiberProd s.P L) (ρ := μ(n))
    (hρ := continuous_mulCircle _ hpos(n)) (b := x) z
  rw [← FiberProd.mk_fst_snd w, PrincipalBundle.Equiv.extend_toEquiv_mk,
    PrincipalBundle.Equiv.fiberProd_toEquiv_mk]
  exact OrthonormalFrameLift.twistEquiv_toEquiv_mk _ _ _ _ _ φ ψ x w.fst w.snd a

/-- **The equivalence `s ⊗ (B × U(1)) ≃ s` is smooth.** -/
theorem contMDiff_fiberwiseMap_twistTrivialEquiv :
    ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ s.twistTrivialEquiv.toEquiv x) := by
  -- The inverse is `p ↦ [(p, 1), 1]`.
  have hsymm : (fun x ↦ ⇑(s.twistTrivialEquiv.toEquiv x).symm) = fun x ↦
      s.twistInl (Bundle.Trivial B Circle) x ∘ fun p ↦
        FiberProd.mk (Q := Bundle.Trivial B Circle) p (1 : Circle) :=
    funext fun x ↦ funext fun p ↦ (Equiv.symm_apply_eq _).2 <| by
      rw [Function.comp_apply, twistTrivialEquiv_toEquiv_twistInl_mk, map_one, op_one, one_smul]
  have h : ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n))
        fun x ↦ (s.twistTrivialEquiv.toEquiv x).symm) := by
    rw [hsymm]
    refine s.contMDiff_fiberwiseMap_twistInl.fiberwiseMap_comp
      (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
        ⟨ManifoldTotalSpace.contMDiff_fiberwiseMap_refl, ?_⟩)
    rw [ManifoldTotalSpace.fiberwiseMap_eq]
    exact (ManifoldTotalSpace.contMDiff_unitSection (B := B) (F := Circle)).comp
      (ManifoldTotalSpace.contMDiff_proj ∞ SpinC(n) s.P IB IC(n))
  refine contMDiff_symm_of_equivariant (fun x ↦ (s.twistTrivialEquiv.toEquiv x).symm)
    (fun x g p ↦ ?_) h
  rw [← OrthonormalFrameLift.Equiv.symm_toEquiv]
  exact s.twistTrivialEquiv.symm.map_smul x p g

variable (L) in
/-- The frame map of the twist after `(p, q) ↦ [(p, q), 1]` is the frame map of `s` after the
projection `(p, q) ↦ p`, because `[(p, q), 1]` has the frame of `p`. -/
theorem fiberwiseMap_frameFiber_twist_comp_twistInl :
    fiberwiseMap (F := SpinC(n) × Circle) (F' := EuclideanOrthogonal(n))
        (fun b ↦ (s.twist L).frameFiber b ∘ s.twistInl L b) =
      fiberwiseMap (F := SpinC(n)) (F' := EuclideanOrthogonal(n)) s.frameFiber ∘
        fiberwiseMap (F := SpinC(n) × Circle) (F' := SpinC(n))
          fun b (z : FiberProd s.P L b) ↦ z.fst := by
  rw [← ManifoldTotalSpace.fiberwiseMap_comp]
  exact congrArg fiberwiseMap (funext fun b ↦ funext fun z ↦ s.frameFiber_twist_twistInl b z)

section FrameMap

variable [FiniteDimensional ℝ F] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  {s}
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := SpinC(n)) (F' := EuclideanOrthogonal(n)) s.frameFiber))

include hs in
variable (L) in
/-- The frame map of the twist after `(p, q) ↦ [(p, q), 1]` is smooth, since it is the frame map of
`s` after the projection `(p, q) ↦ p`. -/
theorem contMDiff_fiberwiseMap_frameFiber_twist_comp_twistInl :
    ContMDiff (IB.prod (IC(n).prod (𝓡 1))) (IB.prod IO(n)) ∞
      (fiberwiseMap (F := SpinC(n) × Circle) (F' := EuclideanOrthogonal(n))
        fun b ↦ (s.twist L).frameFiber b ∘ s.twistInl L b) :=
  s.fiberwiseMap_frameFiber_twist_comp_twistInl L ▸ hs.comp FiberProd.contMDiff_fiberwiseMap_fst

include hs in
variable (L) in
/-- The frame map of the twist of a smooth `Spinᶜ` structure by a smooth principal `U(1)`-bundle
is smooth, because `[(p, q), 1]` has the frame of `p`. -/
theorem contMDiff_fiberwiseMap_frameFiber_twist :
    ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := EuclideanOrthogonal(n)) (s.twist L).frameFiber) :=
  contMDiff_fiberwiseMap_of_comp
    (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange n _)
    (s.twist L).frameFiber_op_smul s.contMDiff_fiberwiseMap_twistInl
    (contMDiff_fiberwiseMap_frameFiber_twist_comp_twistInl L hs)

end FrameMap

variable [ContMDiffFiberBundle ∞ SpinC(n) s.P IB IC(n)]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]

/-- The principal bundle of the twist of a smooth `Spinᶜ` structure by a smooth principal
`U(1)`-bundle is smooth. -/
instance instContMDiffFiberBundleTwist :
    ContMDiffFiberBundle ∞ SpinC(n) (s.twist L).P IB IC(n) :=
  -- The bundle structure of `s.twist L` is that of the extension by definition; stating the
  -- extension first lets instance search find the structure of the fibre product.
  have h : ContMDiffFiberBundle ∞ SpinC(n)
      (Extend (FiberProd s.P L) μ(n) (continuous_mulCircle _ hpos(n))) IB IC(n) :=
    Extend.contMDiffFiberBundle (IC(n).prod (𝓡 1)) (contMDiff_realMulCircle n hpos(n))
  h

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The twisted connection -/

section Connection

variable [IsManifold IB ∞ B]
  (C : SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace SpinC(n) s.P) SpinCLieModel(n) 1)
  (a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1)

/-- The **twisted connection form** `C ⊗ a` of a connection form `C` on the principal bundle of a
`Spinᶜ` structure `s` and a connection form `a` on a principal `U(1)`-bundle `L`: the pushforward
of the product connection form `(C, a)` along `(p, q) ↦ [(p, q), 1]`, a connection form on the
principal bundle of `s.twist L`
(`TauCeti.SpinCStructure.isConnectionForm_twistConnectionForm`). -/
def twistConnectionForm :
    SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace SpinC(n) (s.twist L).P) SpinCLieModel(n) 1 :=
  pushforwardForm (IC(n).prod (𝓡 1)) IC(n) (s.twistInl L) s.contMDiff_fiberwiseMap_twistInl μ(n)
    (FiberProd.prodForm C a)

/-- The twisted connection form is the pushforward of `(C, a)` along `(p, q) ↦ [(p, q), 1]`. -/
theorem twistConnectionForm_def :
    s.twistConnectionForm C a = pushforwardForm (IC(n).prod (𝓡 1)) IC(n) (s.twistInl L)
      s.contMDiff_fiberwiseMap_twistInl μ(n) (FiberProd.prodForm C a) :=
  (rfl)

variable {s C a} [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  (hC : IsConnectionForm C) (ha : IsConnectionForm a)
include hC ha

/-- **The twisted connection form is a connection form.** -/
theorem isConnectionForm_twistConnectionForm : IsConnectionForm (s.twistConnectionForm C a) :=
  (hC.prodForm ha).pushforwardForm (contMDiff_realMulCircle n _) s.twistInl_op_smul

/-- **The twisted connection form on `P ×_B L`**: its pullback along `(p, q) ↦ [(p, q), 1]` is
`dμ ∘ (C, a)`. -/
theorem mpullback_twistConnectionForm :
    SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_twistInl (s.twistConnectionForm C a) =
      SmoothForm.mapCoeff (F := SpinCLieModel(n) × EuclideanSpace ℝ (Fin 1))
        (G := SpinCLieModel(n)) (μ(n).groupLieAlgebraMap (IC(n).prod (𝓡 1)) IC(n))
        (FiberProd.prodForm C a) :=
  (hC.prodForm ha).mpullback_pushforwardForm (contMDiff_realMulCircle n _) s.twistInl_op_smul

/-- **Uniqueness of the twisted connection form**: a connection form on the twist whose pullback
along `(p, q) ↦ [(p, q), 1]` is `dμ ∘ (C, a)` is the twisted connection form. -/
theorem eq_twistConnectionForm
    {C' : SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace SpinC(n) (s.twist L).P) SpinCLieModel(n) 1}
    (hC' : IsConnectionForm C')
    (h : SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_twistInl C' =
      SmoothForm.mapCoeff (F := SpinCLieModel(n) × EuclideanSpace ℝ (Fin 1))
        (G := SpinCLieModel(n)) (μ(n).groupLieAlgebraMap (IC(n).prod (𝓡 1)) IC(n))
        (FiberProd.prodForm C a)) :
    C' = s.twistConnectionForm C a :=
  (hC.prodForm ha).eq_pushforwardForm (contMDiff_realMulCircle n _) s.twistInl_op_smul hC' h

end Connection

end TauCeti.SpinCStructure
