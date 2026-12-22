/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Bilinear
public import TauCeti.Topology.VectorBundle.SpinStructure.Vector

/-!
# Clifford multiplication of a `Spinᶜ` structure as a smooth bundle map

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with half-spinor bundles `W^ε = s.halfSpinorBundle o hQ b ρ hρ ε` and vector bundle
`Λ¹_s = P ×_{Spinᶜ(4)} V` (`TauCeti.SpinCStructure.vectorBundle`), whose fibres are identified with
those of `E` (`TauCeti.SpinCStructure.vectorEquiv`). On every fibre, Clifford multiplication
`c(v) : W^ε_x → W^{ε'}_x` by `v ∈ E x`, for `ε' = -ε` (`TauCeti.SpinCStructure.cliffordMul`), is
model Clifford multiplication read in a frame. This file assembles these fibre maps into one bundle
map and proves that it is smooth. Clifford multiplication by the vectors of a frame is the symbol of
the Dirac operator `D_A ψ = ∑ᵢ c(eᵢ) ∇_{A, eᵢ} ψ` of a `Spinᶜ` connection, so this is the form in
which Clifford multiplication enters the Dirac equation of a `Spinᶜ` structure.

**The model.** On the model, `(v, ψ) ↦ c(v) ψ` is a real-bilinear map `V × S^ε → S^{ε'}`
(`Orientation.HalfSpinModel.cliffordMulL`), and it is `Spinᶜ(4)`-equivariant,
`c(π(g) v) (g ψ) = g (c(v) ψ)` (`Orientation.HalfSpinModel.cliffordMulL_smul_smul`), since the
half-spin representations intertwine Clifford multiplication with the rotation of `Spinᶜ(4)` on
vectors (`Orientation.HalfSpinModel.smul_cliffordMul`).

**The bundle map.** An equivariant bilinear map of model fibres descends to the associated bundles
(`TauCeti.AssociatedBundle.bilinearMap`). The descended map
`c : Λ¹_s → Hom_ℝ (W^ε, W^{ε'})` (`TauCeti.SpinCStructure.cliffordMulVectorBundle`) is the model
map in every frame, `c [p, v] [p, ψ] = [p, c(v) ψ]`, and on each fibre it is Clifford multiplication
by the vectors of `E x` through `vectorEquiv`
(`TauCeti.SpinCStructure.cliffordMulVectorBundle_vectorEquiv`). It satisfies the Clifford relation
`c(v) c(v) = -‖v‖²`, it is skew-adjoint and it scales norms by `‖v‖`.

**Smoothness.** In every associated chart the descended map is the constant model map, so it is a
`C^n` section of the bundle `Hom (Λ¹_s, Hom (W^ε, W^{ε'}))` for every `n`
(`TauCeti.SpinCStructure.contMDiff_cliffordMulVectorBundle`), and it sends `C^n` sections `v` of
`Λ¹_s` and `ψ` of `W^ε` to the `C^n` section `c(v) ψ` of `W^{ε'}`
(`ContMDiff.cliffordMulVectorBundle`). Smoothness is measured in the charts of the associated
bundles, which are those of the principal bundle `P`; no smoothness of `P` itself is used, and when
`P` is a smooth principal bundle these charts form the smooth vector bundle structures of `Λ¹_s` and
`W^ε`.

## Main definitions

* `Orientation.HalfSpinModel.cliffordMulL`: model Clifford multiplication as a continuous real
  bilinear map `V × S^ε → S^{ε'}`.
* `TauCeti.SpinCStructure.cliffordMulVectorBundle`: Clifford multiplication
  `Λ¹_s x → Hom_ℝ (W^ε_x, W^{ε'}_x)` on the fibres of the vector bundle.
* `TauCeti.SpinCStructure.cliffordMulL`: Clifford multiplication `c(v) : W^ε_x → W^{ε'}_x` by the
  vectors of `E x` as a continuous real-bilinear map.

## Main results

* `Orientation.HalfSpinModel.cliffordMulL_smul_smul`: the model map is equivariant.
* `TauCeti.SpinCStructure.cliffordMulVectorBundle_vectorEquiv`: the bundle map is Clifford
  multiplication `c(v)` on each fibre.
* `TauCeti.SpinCStructure.halfSpinorFrame_cliffordMulL`: read in a frame, `c(v)` is model
  Clifford multiplication by the vector frame of `v`.
* `TauCeti.SpinCStructure.cliffordMulVectorBundle_cliffordMulVectorBundle`: the Clifford relation.
* `TauCeti.SpinCStructure.contMDiff_cliffordMulVectorBundle`: the bundle map is a `C^n` section of
  the iterated Hom bundle.
* `ContMDiff.cliffordMulVectorBundle`: the bundle map preserves `C^n` sections.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §3 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§3.2.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_smoothCliffordMulSpace : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The model Clifford multiplication -/

namespace Orientation.HalfSpinModel

open TauCeti.SpinCStructure TauCeti.SpinCStructure.VectorModel

variable (o hQ b ρ hρ) in
/-- **Model Clifford multiplication** `(v, ψ) ↦ c(v) ψ` of the model vectors on the model
half-spinors, `S^ε → S^{ε'}` for `ε' = -ε`, as a continuous real-bilinear map: the Clifford
multiplication `Orientation.HalfSpinModel.cliffordMul` read through `toVector`. -/
def cliffordMulL (hε : ε' = -ε) :
    VectorModel hQ b →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε' :=
  LinearMap.toContinuousBilinearMap
    (LinearMap.restrictScalarsₗ ℝ ℂ (o.HalfSpinModel hQ b ρ hρ ε) (o.HalfSpinModel hQ b ρ hρ ε')
        ℝ ∘ₗ
      cliffordMul hε ∘ₗ (toVector (hQ := hQ) (b := b)).toLinearEquiv.toLinearMap)

/-- Model Clifford multiplication is `c(v) ψ`, read through `toVector`. -/
@[simp]
theorem cliffordMulL_apply_apply (hε : ε' = -ε) (v : VectorModel hQ b)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    cliffordMulL o hQ b ρ hρ hε v ψ = cliffordMul hε (toVector v) ψ :=
  (rfl)

/-- **`Spinᶜ` equivariance of model Clifford multiplication**: `c(π(g) v) (g ψ) = g (c(v) ψ)` for
`g ∈ Spinᶜ(4)` with rotation `π(g)`. -/
theorem cliffordMulL_smul_smul (hε : ε' = -ε) (g : SpinC) (v : VectorModel hQ b)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    cliffordMulL o hQ b ρ hρ hε (g • v) (g • ψ) = g • cliffordMulL o hQ b ρ hρ hε v ψ := by
  -- Read `v` in the coordinates of `b`, where `π(g)` is the rotation of the coordinate group.
  obtain ⟨u, hu⟩ : ∃ u, b.negRealCliffordFormIsometryEquiv hQ u = toVector v :=
    (b.negRealCliffordFormIsometryEquiv hQ).surjective _
  rw [cliffordMulL_apply_apply, cliffordMulL_apply_apply, toVector_smul, ← hu,
    vectorRepresentation_apply, LinearEquiv.coe_toLinearMap,
    OrthonormalBasis.toSpecialOrthogonal_realSpinCGroupHom_apply, smul_cliffordMul]

end Orientation.HalfSpinModel

/-! ### Clifford multiplication on the vector bundle -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b ρ hρ) in
/-- **Clifford multiplication on the vector bundle** `Λ¹_s x → Hom_ℝ (W^ε_x, W^{ε'}_x)` of a
`Spinᶜ` structure of rank four, for `ε' = -ε`: model Clifford multiplication `(v, ψ) ↦ c(v) ψ`
descended to the associated bundles, so that `c [p, v] [p, ψ] = [p, c(v) ψ]` in every frame `p`
(`TauCeti.SpinCStructure.cliffordMulVectorBundle_mk`). Through `vectorEquiv` it is Clifford
multiplication by the vectors of `E x`
(`TauCeti.SpinCStructure.cliffordMulVectorBundle_vectorEquiv`). -/
def cliffordMulVectorBundle (s : SpinCStructure F E 4) (hε : ε' = -ε) (x : X) :
    s.vectorBundle hQ b x →L[ℝ]
      s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε' x :=
  AssociatedBundle.bilinearMap (cliffordMulL o hQ b ρ hρ hε) (cliffordMulL_smul_smul hε) x

/-- **Clifford multiplication in a frame**: `c [p, v] [p, ψ] = [p, c(v) ψ]`. -/
@[simp]
theorem cliffordMulVectorBundle_mk (s : SpinCStructure F E 4) (hε : ε' = -ε) {x : X}
    (p : s.P x) (v : VectorModel hQ b) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    s.cliffordMulVectorBundle o hQ b ρ hρ hε x (AssociatedBundle.mk SpinC p v)
        (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p (cliffordMulL o hQ b ρ hρ hε v ψ) :=
  AssociatedBundle.bilinearMap_mk (cliffordMulL o hQ b ρ hρ hε) (cliffordMulL_smul_smul hε) p v ψ

/-- **The bundle map is Clifford multiplication of the fibre**: for a vector `v` of `E x`, the
bundle map at the class of `v` in `Λ¹_s x` is Clifford multiplication `c(v)`. -/
@[simp]
theorem cliffordMulVectorBundle_vectorEquiv (s : SpinCStructure F E 4) (hε : ε' = -ε) {x : X}
    (v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.cliffordMulVectorBundle o hQ b ρ hρ hε x (s.vectorEquiv hQ b x v) ψ =
      s.cliffordMul o hQ b ρ hρ hε x v ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [vectorEquiv_apply s p, cliffordMulVectorBundle_mk, cliffordMul_mk,
    cliffordMulL_apply_apply, LinearIsometryEquiv.apply_symm_apply]

variable (o hQ b ρ hρ) in
/-- **Clifford multiplication** `c(v) : W^ε_x → W^{ε'}_x` between the half-spinor bundles, for
`ε' = -ε`, as a continuous real-bilinear map of `v ∈ E x` and the half-spinor: the descended bundle
map `TauCeti.SpinCStructure.cliffordMulVectorBundle` read through the isometry
`TauCeti.SpinCStructure.vectorEquiv`. It is `TauCeti.SpinCStructure.cliffordMul`
(`TauCeti.SpinCStructure.cliffordMulL_apply_apply`). -/
def cliffordMulL (s : SpinCStructure F E 4) (hε : ε' = -ε) (x : X) :
    E x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε' x :=
  (s.cliffordMulVectorBundle o hQ b ρ hρ hε x).comp
    (s.vectorEquiv hQ b x).toContinuousLinearEquiv.toContinuousLinearMap

/-- The continuous bilinear Clifford multiplication is `c(v) ψ`. -/
@[simp]
theorem cliffordMulL_apply_apply (s : SpinCStructure F E 4) (hε : ε' = -ε) {x : X}
    (v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.cliffordMulL o hQ b ρ hρ hε x v ψ = s.cliffordMul o hQ b ρ hρ hε x v ψ :=
  cliffordMulVectorBundle_vectorEquiv s hε v ψ

/-- **The continuous bilinear Clifford multiplication in a frame**: read in the model through the
half-spinor frames of a point `p` of the `Spinᶜ` structure, `c(v)` is model Clifford
multiplication by the vector frame of `v`. -/
theorem halfSpinorFrame_cliffordMulL (s : SpinCStructure F E 4) (hε : ε' = -ε) {x : X}
    (p : s.P x) (v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    halfSpinorFrame o hQ b ρ hρ ε' s p (s.cliffordMulL o hQ b ρ hρ hε x v ψ) =
      ρ (ι Q (s.vectorFrame b p v)) (halfSpinorFrame o hQ b ρ hρ ε s p ψ) := by
  rw [cliffordMulL_apply_apply, halfSpinorFrame_cliffordMul]

/-- **The Clifford relation** `c(v) c(v) = -‖v‖²` on the vector bundle. -/
theorem cliffordMulVectorBundle_cliffordMulVectorBundle (s : SpinCStructure F E 4)
    (hε : ε' = -ε) {x : X} (v : s.vectorBundle hQ b x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.cliffordMulVectorBundle o hQ b ρ hρ (neg_eq_iff_eq_neg.mp hε.symm) x v
        (s.cliffordMulVectorBundle o hQ b ρ hρ hε x v ψ) = ((-‖v‖ ^ 2 : ℝ) : ℂ) • ψ := by
  obtain ⟨v, rfl⟩ := (s.vectorEquiv hQ b x).surjective v
  rw [cliffordMulVectorBundle_vectorEquiv, cliffordMulVectorBundle_vectorEquiv,
    cliffordMul_cliffordMul, LinearIsometryEquiv.norm_map]

/-- **Clifford multiplication is skew-adjoint**: `⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫` for `ψ ∈ W^ε_x` and
`φ ∈ W^{ε'}_x`. -/
theorem inner_cliffordMulVectorBundle_left (s : SpinCStructure F E 4) (hε : ε' = -ε) {x : X}
    (v : s.vectorBundle hQ b x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x)
    (φ : s.halfSpinorBundle o hQ b ρ hρ ε' x) :
    ⟪s.cliffordMulVectorBundle o hQ b ρ hρ hε x v ψ, φ⟫_ℂ =
      -⟪ψ, s.cliffordMulVectorBundle o hQ b ρ hρ (neg_eq_iff_eq_neg.mp hε.symm) x v φ⟫_ℂ := by
  obtain ⟨v, rfl⟩ := (s.vectorEquiv hQ b x).surjective v
  rw [cliffordMulVectorBundle_vectorEquiv, cliffordMulVectorBundle_vectorEquiv,
    inner_cliffordMul_left]

/-- Clifford multiplication scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
@[simp]
theorem norm_cliffordMulVectorBundle (s : SpinCStructure F E 4) (hε : ε' = -ε) {x : X}
    (v : s.vectorBundle hQ b x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    ‖s.cliffordMulVectorBundle o hQ b ρ hρ hε x v ψ‖ = ‖v‖ * ‖ψ‖ := by
  obtain ⟨v, rfl⟩ := (s.vectorEquiv hQ b x).surjective v
  rw [cliffordMulVectorBundle_vectorEquiv, norm_cliffordMul, LinearIsometryEquiv.norm_map]

section Smooth

variable {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

/-- **Clifford multiplication is a smooth bundle map**: `x ↦ c_x` is a `C^n` section of the bundle
`Hom (Λ¹_s, Hom (W^ε, W^{ε'}))`, for every `n`, in the charts of the associated bundles. -/
theorem contMDiff_cliffordMulVectorBundle (s : SpinCStructure F E 4) (hε : ε' = -ε) :
    ContMDiff IB (IB.prod 𝓘(ℝ, VectorModel hQ b →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε')) n
      (fun x ↦ TotalSpace.mk' (VectorModel hQ b →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε') x
          (s.cliffordMulVectorBundle o hQ b ρ hρ hε x)) :=
  AssociatedBundle.contMDiff_bilinearMap _ _

end Smooth

end TauCeti.SpinCStructure

section Smooth

open TauCeti TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {s : SpinCStructure F E 4} {f : M → X} {v : ∀ m, s.vectorBundle hQ b (f m)}
  {ψ : ∀ m, s.halfSpinorBundle o hQ b ρ hρ ε (f m)}

/-- **Clifford multiplication preserves smooth sections**: for `C^n` families `v` of vectors and
`ψ` of half-spinors over a common base map, `c(v) ψ` is a `C^n` family of half-spinors. -/
theorem ContMDiff.cliffordMulVectorBundle (hε : ε' = -ε)
    (hv : ContMDiff IM (IB.prod 𝓘(ℝ, VectorModel hQ b)) n
      (fun m ↦ (⟨f m, v m⟩ : TotalSpace (VectorModel hQ b) (s.vectorBundle hQ b))))
    (hψ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) n
      (fun m ↦ (⟨f m, s.cliffordMulVectorBundle o hQ b ρ hρ hε (f m) (v m) (ψ m)⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ ε') (s.halfSpinorBundle o hQ b ρ hρ ε'))) :=
  hv.associatedBundleBilinearMap _ _ hψ

end Smooth
