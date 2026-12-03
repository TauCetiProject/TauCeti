/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Determinant
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor

/-!
# The determinant line of a half-spinor bundle as a smooth line bundle

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` over a manifold, with
half-spinor bundle `W^ε = s.halfSpinorBundle o hQ b ρ hρ ε` of complex rank two and determinant
line `L = s.determinantLine`. A nonzero alternating form `ω` on the model half-spinors identifies
`⋀² W^ε_x` with `L_x` on every fibre, by `[p, ψ₁] ∧ [p, ψ₂] ↦ [p, ω(ψ₁, ψ₂)]` in every frame `p`
(`TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv`). This file shows that these fibre
isomorphisms form a `C^k` diffeomorphism `det W^ε ≃ L` of total spaces, for every `k`
(`TauCeti.SpinCStructure.halfSpinorDetDiffeomorph`): the identifications `det W⁺ ≃ L ≃ det W⁻` of
the determinant lines of the half-spinor bundles with the determinant line of the `Spinᶜ`
structure are isomorphisms of smooth complex line bundles.

The form `ω`, read in the model `DeterminantModel 4` of `L`, is an equivariant alternating map,
since `Spinᶜ(4)` scales `ω` by its determinant character
(`Orientation.HalfSpinModel.alternatingMap_smul`). Its descent to the fibres is the determinant
pairing `TauCeti.SpinCStructure.halfSpinorDetAlternatingMap`, so the determinant line isomorphism
of the associated bundles (`TauCeti.AssociatedBundle.detDiffeomorph`) is
`exteriorPowerHalfSpinorEquiv` on every fibre
(`TauCeti.SpinCStructure.halfSpinorDetDiffeomorph_apply`).

Smoothness is measured, as for the Clifford map and the canonical spinor of `s`
(`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap`), in the charts of the associated
bundles, which are those of the principal bundle of `s`; no smoothness of the principal bundle
itself is used. When it is a smooth principal bundle, these charts form the smooth vector bundle
structures of `W^ε`, of its complex determinant line and of `L`.

## Main definitions

* `TauCeti.SpinCStructure.halfSpinorDetDiffeomorph`: the isomorphism `det W^ε ≃ L` as a `C^k`
  diffeomorphism of total spaces.

## Main results

* `TauCeti.SpinCStructure.halfSpinorDetDiffeomorph_apply`: on each fibre it is
  `exteriorPowerHalfSpinorEquiv`.
* `TauCeti.SpinCStructure.halfSpinorDetDiffeomorph_symm_apply`: on each fibre its inverse is the
  inverse of `exteriorPowerHalfSpinorEquiv`.
* `TauCeti.SpinCStructure.halfSpinorDetDiffeomorph_mk`: in a frame `p` it sends
  `[p, ψ₀] ∧ [p, ψ₁]` to `[p, ω(ψ₀, ψ₁)]`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§3.2.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle Module Module.End MulOpposite TauCeti CliffordAlgebra

open scoped Manifold

universe w

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- The model alternating form `ω`, read in the model of the determinant line. -/
private def detForm (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) :
    o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] DeterminantModel 4 :=
  DeterminantModel.toComplex.symm.toLinearEquiv.toLinearMap.compAlternatingMap ω

private theorem detForm_apply (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ)
    (ψ : Fin 2 → o.HalfSpinModel hQ b ρ hρ ε) :
    detForm ω ψ = DeterminantModel.toComplex.symm (ω ψ) :=
  (rfl)

/-- The model form is equivariant, since `Spinᶜ(4)` scales `ω` by its determinant character. -/
private theorem detForm_smul (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) (g : SpinC)
    (ψ : Fin 2 → o.HalfSpinModel hQ b ρ hρ ε) :
    detForm ω (fun i ↦ g • ψ i) = g • detForm ω ψ := by
  rw [detForm_apply, detForm_apply, Orientation.HalfSpinModel.alternatingMap_smul h₂,
    DeterminantModel.smul_toComplex_symm, smul_eq_mul]

private theorem detForm_ne_zero {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ}
    (hω : ω ≠ 0) : detForm ω ≠ 0 := by
  refine fun h ↦ hω (AlternatingMap.ext fun ψ ↦ ?_)
  have := congr($h ψ)
  rwa [detForm_apply, zero_apply, LinearIsometryEquiv.map_eq_zero_iff] at this

/-- The descent of the model form to the fibres is the determinant pairing of `W^ε`. -/
private theorem alternatingMap_detForm
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) (x : X) :
    AssociatedBundle.alternatingMap SpinC s.P (detForm ω) x =
      s.halfSpinorDetAlternatingMap h₂ ω x := by
  obtain ⟨p⟩ := s.nonempty_P x
  refine AlternatingMap.ext fun v ↦ ?_
  -- Every vector of the fibre is a class `[p, ψ]` in the frame `p`.
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Fin 2 → o.HalfSpinModel hQ b ρ hρ ε,
      (fun i ↦ AssociatedBundle.mk SpinC p (ψ i)) = v :=
    ⟨fun i ↦ ((AssociatedBundle.mk_bijective (G := SpinC) p).2 (v i)).choose,
      funext fun i ↦ ((AssociatedBundle.mk_bijective (G := SpinC) p).2 (v i)).choose_spec⟩
  rw [AssociatedBundle.alternatingMap_mk (detForm_smul h₂ ω), halfSpinorDetAlternatingMap_mk,
    detForm_apply]

variable (k : WithTop ℕ∞) in
/-- **The determinant line of a half-spinor bundle as a smooth line bundle.** If the model
half-spinors have complex dimension two, a nonzero alternating form `ω` on them induces a `C^k`
diffeomorphism `det W^ε ≃ L` from the total space of the complex determinant line of the
half-spinor bundle `W^ε` to that of the determinant line `L` of the `Spinᶜ` structure, for every
`k`, over the identity of the base and given on each fibre by
`TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv`
(`TauCeti.SpinCStructure.halfSpinorDetDiffeomorph_apply`). Smoothness is measured in the charts
of the associated bundles, which come from the trivializations of the principal bundle of `s`. -/
def halfSpinorDetDiffeomorph (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (s : SpinCStructure F E 4) {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ}
    (hω : ω ≠ 0) :
    TotalSpace ℂ (DetBundle ℂ (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε))
      ≃ₘ^k⟮IB.prod 𝓘(ℝ, ℂ), IB.prod 𝓘(ℝ, DeterminantModel 4)⟯
      TotalSpace (DeterminantModel 4) s.determinantLine :=
  AssociatedBundle.detDiffeomorph SpinC s.P k
    (Orientation.HalfSpinModel.toEigenspace.finrank_eq.trans h₂)
    (DeterminantModel.finrank_eq_one 4) (detForm_smul h₂ ω) (detForm_ne_zero hω)

/-- **The smooth isomorphism `det W^ε ≃ L` is `exteriorPowerHalfSpinorEquiv` on each fibre**,
after identifying the fibre of the determinant line `TauCeti.DetBundle` with `⋀² W^ε_x`. -/
theorem halfSpinorDetDiffeomorph_apply
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) (k : WithTop ℕ∞)
    (w : TotalSpace ℂ
      (DetBundle ℂ (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε))) :
    halfSpinorDetDiffeomorph (IB := IB) k h₂ s hω w =
      ⟨w.proj, s.exteriorPowerHalfSpinorEquiv h₂ hω w.proj
        (LinearEquiv.ofEq _ _ (congrArg (⋀[ℂ]^· (s.halfSpinorBundle o hQ b ρ hρ ε w.proj))
          (Orientation.HalfSpinModel.toEigenspace.finrank_eq.trans h₂))
          (DetBundle.linearEquiv ℂ _ _ w.proj w.snd))⟩ := by
  rw [halfSpinorDetDiffeomorph, AssociatedBundle.detDiffeomorph_apply,
    AssociatedBundle.detMap_apply, alternatingMap_detForm h₂]
  -- Both linear maps out of `⋀² W^ε_x` send `ψ₀ ∧ ψ₁` to the determinant pairing of `ψ₀, ψ₁`.
  have h : exteriorPower.alternatingMapLinearEquiv (s.halfSpinorDetAlternatingMap h₂ ω w.proj) =
      (s.exteriorPowerHalfSpinorEquiv h₂ hω w.proj).toLinearMap :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun ψ ↦ by
      simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_coe,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, exteriorPowerHalfSpinorEquiv_ιMulti])
  exact congr(⟨w.proj, $h _⟩)

/-- **The inverse of the smooth isomorphism `det W^ε ≃ L` is the inverse of
`exteriorPowerHalfSpinorEquiv` on each fibre**, followed by the identification of `⋀² W^ε_x` with
the fibre of the determinant line `TauCeti.DetBundle`. -/
@[simp]
theorem halfSpinorDetDiffeomorph_symm_apply
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) (k : WithTop ℕ∞)
    (z : TotalSpace (DeterminantModel 4) s.determinantLine) :
    (halfSpinorDetDiffeomorph (IB := IB) k h₂ s hω).symm z =
      ⟨z.proj, (DetBundle.linearEquiv ℂ _ _ z.proj).symm
        (LinearEquiv.ofEq _ _ (congrArg (⋀[ℂ]^· (s.halfSpinorBundle o hQ b ρ hρ ε z.proj))
          (Orientation.HalfSpinModel.toEigenspace.finrank_eq.trans h₂)).symm
          ((s.exteriorPowerHalfSpinorEquiv h₂ hω z.proj).symm z.snd))⟩ := by
  apply (halfSpinorDetDiffeomorph (IB := IB) k h₂ s hω).injective
  rw [Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply, halfSpinorDetDiffeomorph_apply,
    ← LinearEquiv.ofEq_symm (congrArg (⋀[ℂ]^· (s.halfSpinorBundle o hQ b ρ hρ ε z.proj))
      (Orientation.HalfSpinModel.toEigenspace.finrank_eq.trans h₂))]
  simp only [LinearEquiv.apply_symm_apply]

/-- **The smooth isomorphism `det W^ε ≃ L` in a frame**: in every frame `p` of the principal bundle
over `x`, it sends `[p, ψ₀] ∧ [p, ψ₁]` to `[p, ω(ψ₀, ψ₁)]`. -/
@[simp]
theorem halfSpinorDetDiffeomorph_mk
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) (k : WithTop ℕ∞) {x : X}
    (p : s.P x) (ψ : Fin 2 → o.HalfSpinModel hQ b ρ hρ ε) :
    halfSpinorDetDiffeomorph (IB := IB) k h₂ s hω
        ⟨x, exteriorPower.ιMulti ℂ (finrank ℂ (o.HalfSpinModel hQ b ρ hρ ε)) fun i ↦
          AssociatedBundle.mk SpinC p (ψ (Fin.cast
            (Orientation.HalfSpinModel.toEigenspace.finrank_eq.trans h₂) i))⟩ =
      ⟨x, AssociatedBundle.mk SpinC p (DeterminantModel.toComplex.symm (ω ψ))⟩ := by
  rw [halfSpinorDetDiffeomorph, AssociatedBundle.detDiffeomorph_apply,
    AssociatedBundle.detMap_ιMulti_mk _ (detForm_smul h₂ ω), detForm_apply]

end TauCeti.SpinCStructure
