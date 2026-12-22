/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.HalfSpinorSplitting
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# The splitting of a half-spinor bundle by a smooth nonvanishing section

Let `s` be a `Spinᶜ` structure of rank four over a manifold `X`, whose half-spinor bundle `W^ε`
(`TauCeti.SpinCStructure.halfSpinorBundle`) has complex rank two, with determinant line `L`
(`TauCeti.SpinCStructure.determinantLine`), and let `ω` be a nonzero alternating form on the model
half-spinors. A nonzero vector `v ∈ W^ε_x` splits the fibre as `W^ε_x ≃ ℂ × L_x`,
`ψ ↦ (⟪v, ψ⟫, ω(v, ψ))` (`TauCeti.SpinCStructure.halfSpinorEquivProd`), and the splittings by the
values of a continuous nowhere-vanishing section `u` form an isomorphism of topological vector
bundles `W^ε ≃ 1 ⊕ L` (`TauCeti.SpinCStructure.halfSpinorProdHomeomorph`). This file shows that
when `u` is a `C^n` section, these splittings form a `C^n` isomorphism of vector bundles
(`TauCeti.SpinCStructure.halfSpinorProdDiffeomorph`). For the canonical `Spinᶜ` structure of an
almost Hermitian four-manifold and its canonical spinor `u₀`, which is smooth
(`TauCeti.OrthonormalFrameBundle.contMDiff_canonicalSpinor`), this is the splitting in which
Taubes writes a positive spinor as `α u₀ + β`; it lets the large-parameter Seiberg–Witten
equations for a smooth spinor be read as equations for the smooth pair `(α, β)`.

Smoothness is measured, as for the Clifford map and the quadratic two-form of `s`
(`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap`), in the charts of the associated
bundles `W^ε` and `L`, which are those of the principal bundle of `s`; no smoothness of the
principal bundle itself is used. The complex vector bundles are read as real vector bundles over
the real base.

* **The forward map.** The trivial component `⟪u x, ψ⟫` is a Hermitian pairing of smooth maps
  into an associated bundle, hence smooth (`ContMDiff.inner_associatedBundle`); the component
  `ω(u x, ψ)` is the descent of the equivariant model pairing of `ω`, hence smooth
  (`ContMDiff.associatedBundleBilinearMap`). So the splitting is `C^n` from the total space of
  `W^ε` to that of `1 ⊕ L` (`TauCeti.SpinCStructure.contMDiff_totalSpaceMk_halfSpinorEquivProd`).
* **The inverse.** The fibres have finite rank, so the inverses of a `C^n` family of fibrewise
  linear isomorphisms form a `C^n` family (`TauCeti.bundleDiffeomorph`). On sections, a section
  `ψ` of `W^ε` is `C^n` exactly when its components `⟪u, ψ⟫` and `ω(u, ψ)` are
  (`TauCeti.SpinCStructure.contMDiff_totalSpaceMk_iff_halfSpinorEquivProd`), and a `C^n` function
  `a` and a `C^n` section `l` of `L` give the `C^n` section of `W^ε` with components `(a, l)`
  (`TauCeti.SpinCStructure.contMDiff_halfSpinorEquivProd_symm`).

## Main definitions

* `TauCeti.SpinCStructure.halfSpinorProdDiffeomorph`: the `C^n` bundle isomorphism `W^ε ≃ 1 ⊕ L`
  given by a `C^n` nowhere-vanishing section.

## Main results

* `TauCeti.SpinCStructure.contMDiff_fst_halfSpinorEquivProd`,
  `TauCeti.SpinCStructure.contMDiff_snd_halfSpinorEquivProd`: for a `C^n` nowhere-vanishing
  section, the two components of the splitting are `C^n` on total spaces.
* `TauCeti.SpinCStructure.contMDiff_totalSpaceMk_halfSpinorEquivProd`: the splitting is `C^n`
  from the total space of `W^ε` to that of `1 ⊕ L`.
* `TauCeti.SpinCStructure.toHomeomorph_halfSpinorProdDiffeomorph`: the underlying homeomorphism is
  the topological splitting `TauCeti.SpinCStructure.halfSpinorProdHomeomorph`.
* `TauCeti.SpinCStructure.contMDiff_totalSpaceMk_iff_halfSpinorEquivProd`,
  `TauCeti.SpinCStructure.contMDiff_halfSpinorEquivProd_symm`: a section is `C^n` exactly when its
  two components are, and `C^n` components give a `C^n` section.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §5.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold InnerProductSpace

universe w

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
  {h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2} {s : SpinCStructure F E 4}
  {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} {u : ∀ x, s.halfSpinorBundle o hQ b ρ hρ ε x}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X] {n : WithTop ℕ∞}

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- The model determinant pairing of `ω` as a real-bilinear map, the form in which its descent to
the associated bundles is measured over the real base. -/
private def halfSpinorDetPairingReal (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) :
    o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] DeterminantModel 4 :=
  (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
    ((halfSpinorDetPairing ω).restrictScalars ℝ)

private theorem halfSpinorDetPairingReal_apply (ψ φ : o.HalfSpinModel hQ b ρ hρ ε) :
    halfSpinorDetPairingReal ω ψ φ = halfSpinorDetPairing ω ψ φ :=
  (rfl)

include h₂ in
private theorem halfSpinorDetPairingReal_smul_smul (g : SpinC)
    (ψ φ : o.HalfSpinModel hQ b ρ hρ ε) :
    halfSpinorDetPairingReal ω (g • ψ) (g • φ) = g • halfSpinorDetPairingReal ω ψ φ := by
  simp only [halfSpinorDetPairingReal_apply, halfSpinorDetPairing_smul_smul h₂]

/-- The real descent of the model determinant pairing is the determinant pairing `ω(v, ψ)`. -/
private theorem bilinearMap_halfSpinorDetPairingReal_apply {x : X}
    (v ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    AssociatedBundle.bilinearMap (P := s.P) (halfSpinorDetPairingReal ω)
        (halfSpinorDetPairingReal_smul_smul (h₂ := h₂)) x v ψ =
      s.halfSpinorDetAlternatingMap h₂ ω x ![v, ψ] := by
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk v
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ ε) p).2 ψ
  rw [AssociatedBundle.bilinearMap_mk, halfSpinorDetAlternatingMap_mk_mk,
    halfSpinorDetPairingReal_apply, halfSpinorDetPairing_apply]

/-- **The trivial component of the splitting is `C^n`** on the total space of `W^ε`, for the
splittings by the values of a `C^n` nowhere-vanishing section `u`. -/
theorem contMDiff_fst_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    ContMDiff (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) 𝓘(ℝ, ℂ) n
      fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ↦
        (s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd).1 := by
  simp only [halfSpinorEquivProd_apply]
  exact (hc.comp (contMDiff_proj _)).inner_associatedBundle contMDiff_id

/-- **The determinant-line component of the splitting is `C^n`** from the total space of `W^ε` to
that of `L`, for the splittings by the values of a `C^n` nowhere-vanishing section `u`. -/
theorem contMDiff_snd_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    ContMDiff (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) (IB.prod 𝓘(ℝ, DeterminantModel 4)) n
      fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ↦
        TotalSpace.mk' (DeterminantModel 4) z.proj
          (s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd).2 := by
  refine ((hc.comp (contMDiff_proj _)).associatedBundleBilinearMap
    (halfSpinorDetPairingReal ω) (halfSpinorDetPairingReal_smul_smul (h₂ := h₂))
    (w := fun z ↦ z.snd) contMDiff_id).congr fun z ↦ ?_
  rw [halfSpinorEquivProd_apply, bilinearMap_halfSpinorDetPairingReal_apply]

/-- **The splitting is `C^n` on total spaces**: for the splittings by the values of a `C^n`
nowhere-vanishing section `u`, the map sending `ψ ∈ W^ε_x` to `(⟪u x, ψ⟫, ω(u x, ψ))` in the fibre
`ℂ × L_x` of the sum of the trivial line bundle and the determinant line is `C^n` from the total
space of `W^ε` to that of `1 ⊕ L`. -/
theorem contMDiff_totalSpaceMk_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    ContMDiff (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (IB.prod 𝓘(ℝ, ℂ × DeterminantModel 4)) n
      fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ↦
        (⟨z.proj, s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd⟩ :
          TotalSpace (ℂ × DeterminantModel 4) (Trivial X ℂ ×ᵇ s.determinantLine)) :=
  fun z ↦ Bundle.contMDiffAt_totalSpace_prod_iff.2
    ⟨Trivial.contMDiffAt_mk_iff.2 ⟨contMDiff_proj _ z,
      contMDiff_fst_halfSpinorEquivProd (h₂ := h₂) hω hu hc z⟩,
      contMDiff_snd_halfSpinorEquivProd (h₂ := h₂) hω hu hc z⟩

variable (h₂ s) in
/-- **The splitting `W^ε ≃ 1 ⊕ L` of a half-spinor bundle by a `C^n` nowhere-vanishing section**,
as a `C^n` isomorphism of vector bundles: the `C^n` diffeomorphism of total spaces that sends
`ψ ∈ W^ε_x` to `(⟪u x, ψ⟫, ω(u x, ψ))` in the fibre `ℂ × L_x` of the sum of the trivial line
bundle and the determinant line (`TauCeti.SpinCStructure.halfSpinorProdDiffeomorph_apply`). Its
underlying homeomorphism is the topological splitting
`TauCeti.SpinCStructure.halfSpinorProdHomeomorph`; the inverse is `C^n` because the fibres are
finite-dimensional. -/
def halfSpinorProdDiffeomorph (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ≃ₘ^n⟮
      IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε), IB.prod 𝓘(ℝ, ℂ × DeterminantModel 4)⟯
      TotalSpace (ℂ × DeterminantModel 4) (Trivial X ℂ ×ᵇ s.determinantLine) :=
  -- The fibrewise splittings, read as real linear isomorphisms over the real base.
  bundleDiffeomorph (E₂ := Trivial X ℂ ×ᵇ s.determinantLine)
    (fun x ↦ (s.halfSpinorEquivProd h₂ hω (hu x)).restrictScalars' ℝ)
    (by simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using
      contMDiff_totalSpaceMk_halfSpinorEquivProd (h₂ := h₂) hω hu hc)

/-- The `C^n` bundle isomorphism `W^ε ≃ 1 ⊕ L` is the fibrewise splitting by the values of `u`. -/
@[simp]
theorem halfSpinorProdDiffeomorph_apply (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    (z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε)) :
    s.halfSpinorProdDiffeomorph h₂ hω hu hc z =
      ⟨z.proj, s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd⟩ := by
  rw [halfSpinorProdDiffeomorph, bundleDiffeomorph_apply,
    ContinuousLinearEquiv.coe_restrictScalars']

/-- The inverse of the `C^n` bundle isomorphism `W^ε ≃ 1 ⊕ L` is the inverse of the fibrewise
splitting by the values of `u`. -/
@[simp]
theorem halfSpinorProdDiffeomorph_symm_apply (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    (z : TotalSpace (ℂ × DeterminantModel 4) (Trivial X ℂ ×ᵇ s.determinantLine)) :
    (s.halfSpinorProdDiffeomorph h₂ hω hu hc).symm z =
      ⟨z.proj, (s.halfSpinorEquivProd h₂ hω (hu z.proj)).symm z.snd⟩ := by
  rw [halfSpinorProdDiffeomorph, bundleDiffeomorph_symm_apply,
    ContinuousLinearEquiv.coe_restrictScalars'_symm]

/-- The underlying homeomorphism of the `C^n` bundle isomorphism `W^ε ≃ 1 ⊕ L` is the
topological splitting `TauCeti.SpinCStructure.halfSpinorProdHomeomorph`. -/
@[simp]
theorem toHomeomorph_halfSpinorProdDiffeomorph (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    (s.halfSpinorProdDiffeomorph h₂ hω hu hc).toHomeomorph =
      s.halfSpinorProdHomeomorph h₂ hω hu hc.continuous :=
  Homeomorph.ext fun z ↦ by
    rw [Diffeomorph.coe_toHomeomorph, halfSpinorProdDiffeomorph_apply,
      halfSpinorProdHomeomorph_apply]

/-- **`C^n` components give a `C^n` section of `W^ε`**: for the splitting by a `C^n`
nowhere-vanishing section `u`, a `C^n` function `a` and a `C^n` section `l` of the determinant
line give the `C^n` section of `W^ε` with components `(a x, l x)`, that is,
`(a x / ‖u x‖²) u x + β x` with `β x` the vector of the complementary summand of component `l x`
(`TauCeti.SpinCStructure.smul_add_halfSpinorEquivProd_symm_zero`). -/
theorem contMDiff_halfSpinorEquivProd_symm (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    {a : X → ℂ} {l : ∀ x, s.determinantLine x} (ha : ContMDiff IB 𝓘(ℝ, ℂ) n a)
    (hl : ContMDiff IB (IB.prod 𝓘(ℝ, DeterminantModel 4)) n
      fun x ↦ TotalSpace.mk' (DeterminantModel 4) x (l x)) :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n fun x ↦
      TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x
        ((s.halfSpinorEquivProd h₂ hω (hu x)).symm (a x, l x)) := by
  have h : ContMDiff IB (IB.prod 𝓘(ℝ, ℂ × DeterminantModel 4)) n fun x ↦
      (⟨x, (a x, l x)⟩ : TotalSpace (ℂ × DeterminantModel 4) (Trivial X ℂ ×ᵇ s.determinantLine)) :=
    fun x ↦ Bundle.contMDiffAt_totalSpace_prod_iff.2
      ⟨Trivial.contMDiffAt_mk_iff.2 ⟨contMDiffAt_id, ha x⟩, hl x⟩
  exact ((s.halfSpinorProdDiffeomorph h₂ hω hu hc).symm.contMDiff.comp h).congr fun x ↦ by
    rw [Function.comp_apply, halfSpinorProdDiffeomorph_symm_apply]

/-- **A section of `W^ε` is `C^n` exactly when its two components are**: for the splitting by a
`C^n` nowhere-vanishing section `u`, a section `ψ` of `W^ε` is `C^n` if and only if its trivial
component `x ↦ ⟪u x, ψ x⟫` is `C^n` and its component `x ↦ ω(u x, ψ x)` is a `C^n` section of the
determinant line. -/
theorem contMDiff_totalSpaceMk_iff_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ ε x} :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
        (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (ψ x)) ↔
      ContMDiff IB 𝓘(ℝ, ℂ) n (fun x ↦ (s.halfSpinorEquivProd h₂ hω (hu x) (ψ x)).1) ∧
        ContMDiff IB (IB.prod 𝓘(ℝ, DeterminantModel 4)) n (fun x ↦
          TotalSpace.mk' (DeterminantModel 4) x (s.halfSpinorEquivProd h₂ hω (hu x) (ψ x)).2) := by
  refine ⟨fun hψ ↦ ⟨(contMDiff_fst_halfSpinorEquivProd (h₂ := h₂) hω hu hc).comp hψ,
    (contMDiff_snd_halfSpinorEquivProd (h₂ := h₂) hω hu hc).comp hψ⟩, fun ⟨ha, hl⟩ ↦ ?_⟩
  refine (contMDiff_halfSpinorEquivProd_symm (h₂ := h₂) hω hu hc ha hl).congr fun x ↦ ?_
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

end TauCeti.SpinCStructure
