/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Fiber.Monodromy
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold

/-!
# Transport along seamed strips and the energy identity on the reference-cylinder cover

Let `ψ` be a homeomorphism of a manifold `M`, `γ₀` a `ψ`-seamed path and `C` its path component.
The Floer theory of a symplectomorphism lifts generators to the reference-cylinder cover
`TauCeti.Floer.ReferenceCylinderCover γ₀ Iω Ic` of `C`, on whose fibres the action of a
Hamiltonian is a function (`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction`).
A Floer strip runs from an input path `γ` to an output path `γ'`. This file lifts it to the cover:
a lift of the output end determines the lift of the input end, and their actions differ by the
energy of the strip.

A smooth reference cylinder `v` from `γ` to `γ'` is a path of seamed paths. Run backwards, from
`γ'` to `γ`, it transports the fibre of the cover over `γ'` to the fibre over `γ` by monodromy
(`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverTransport`). On the point of a
reference cylinder `w` from `γ'` to `γ₀` this transport is the point of the glued reference
cylinder from `γ` that runs through `v` and then through `w`
(`referenceCylinderCoverTransport_toReferenceCylinderCover`). The transport along two glued
reference cylinders is the composite of their transports
(`referenceCylinderCoverTransport_rectangleTrans`), and it commutes with the deck action of the
period group (`referenceCylinderCoverTransport_vadd`).

Let `v` be the rescaled restriction to `[a, b] × ℝ` of a smooth seamed strip `u`. A point `e` of
the fibre over the output path `γ' = u(b, ·)` is a lift of the output end, and its transport `T e`
along `v` is the lift of the input end `γ = u(a, ·)` that follows the strip. For a nondegenerate
closed two-form `σ` preserved by `φ`, with `ψ = φ⁻¹`, and an `s`-dependent family of Hamiltonians
`G_z`, the energy identity reads

`E(u) = A_{G(b, ·)}(e) - A_{G(a, ·)}(T e) + ∫∫ ∂_s G(s, t, u(s, t))`

(`integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub_add_integral`), for the action
`A_H(γ, w) = -∫_w σ - ∫₀¹ H(t, γ(t)) dt` on the fibres of the cover. No vanishing of `σ` on seamed
tori is assumed: the area of a torus swept out by a loop of seamed paths is recorded by the deck
group of the cover, through the recapping law
(`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_vadd`).

For a solution of the Floer equation and almost complex structures tamed by `σ` the energy density
is nonnegative, so:

* the action on the cover increases along a seamed Floer strip, from the lift of the input end to
  that of the output end (`referenceCylinderCoverAction_le_referenceCylinderCoverAction`);
* antitone homotopies preserve the action filtration on the cover
  (`referenceCylinderCoverAction_le_referenceCylinderCoverAction_of_antitone`);
* a seamed continuation strip from `H₀` to `H₁` shifts it by at most `∫₀¹ h` when
  `H₁ - H₀ ≤ h`
  (`referenceCylinderCoverAction_le_referenceCylinderCoverAction_add_of_continuationHomotopy`).

These are the reference-cylinder-cover forms of the energy identities of seamed strips relative
to a reference path in `TauCeti.Geometry.Symplectic.Floer.CylinderAction`, which assume that `σ`
vanishes on seamed tori.

## Main definitions

* `TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverTransport`: the transport of the
  reference-cylinder cover along a reference cylinder, from the fibre over its final path to the
  fibre over its initial path.

## Main results

* `referenceCylinderCoverTransport_toReferenceCylinderCover`: the transport of the point of a
  reference cylinder is the point of the glued cylinder.
* `referenceCylinderCoverTransport_rectangleTrans`: the transport along glued reference cylinders
  is the composite of their transports.
* `TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverTransport_vadd`: the transport
  commutes with the deck action of the period group.
* `referenceCylinderCoverAction_referenceCylinderCoverTransport_sub`: the action shift of the
  transport along a reference cylinder is the shift of the actions measured against reference
  cylinders, which reduces the estimates below to those of `TauCeti.cylinderAction`.
* `integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub_add_integral`,
  `integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub`: the energy of a seamed strip
  is the increase of the action on the cover, plus the integrated curvature.
* `referenceCylinderCoverAction_le_referenceCylinderCoverAction`: the action on the cover
  increases along seamed Floer strips.
* `referenceCylinderCoverAction_le_referenceCylinderCoverAction_of_antitone`,
  `referenceCylinderCoverAction_le_referenceCylinderCoverAction_add_of_continuationHomotopy`: the
  action filtration on the cover under antitone homotopies and continuation strips.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on the action and energy of strips through paths seamed by a symplectomorphism.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the energy identity on the covering space of
  the loop space.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
-/

public section

noncomputable section

open Set Function MeasureTheory CategoryTheory AlgebraicTopology TauCeti.UniversalCover
open scoped Manifold ContDiff

namespace TauCeti.Floer

namespace IsSmoothReferenceCylinder

variable {E HM M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- For a seamed strip `u` from `γ = u (a, ·)` to `γ' = u (b, ·)` and a reference cylinder `r'`
from `γ'`, the start of `r'` is the end `u (b, ·)` of the strip for all times `t`: both are the
seamed extension of `γ'`. -/
private theorem apply_zero_eq_of_comp_prodMap_affine {ψ : M ≃ₜ M} {γ γ' γ₀ : SeamedPath ψ}
    {u r' : ℝ × ℝ → M} {a b : ℝ} (hr' : IsSmoothReferenceCylinder I ψ γ' γ₀ r')
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hseam : ∀ s t, u (s, t + 1) = ψ (u (s, t)))
    (h₀ : ∀ t : unitInterval, u (a, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (b, t) = γ'.val t)
    (t : ℝ) : r' (0, t) = u (b, t) := by
  -- The rescaled strip is a reference cylinder ending at `γ'`, whose end at `s = 1` is `u (b, ·)`.
  simpa using
    ((isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁).apply_one_eq_apply_zero hr'
      t).symm

/-! ### Transport along a reference cylinder -/

section Transport

variable {ψ : M ≃ₜ M} {γ γ' γ₀ : SeamedPath ψ} {v w : ℝ × ℝ → M}
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
  (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℤ)

/-- **Transport of the reference-cylinder cover along a reference cylinder.** For a smooth
reference cylinder `v` from `γ` to `γ'`, with `γ'` in the path component of `γ₀`, the monodromy of
the reference-cylinder cover along the path of seamed paths of `v`, run backwards from `γ'` to
`γ`: it carries the fibre over `γ'` to the fibre over `γ`. When `v` is a rescaled Floer strip, it
carries a lift of the output end of the strip to the lift of its input end. -/
def referenceCylinderCoverTransport (hv : IsSmoothReferenceCylinder I ψ γ γ' v)
    (hγ' : γ' ∈ pathComponent γ₀) :
    referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ', hγ'⟩} → referenceCylinderCoverProj γ₀ Iω Ic ⁻¹'
      {⟨γ, hv.mem_pathComponent_of_mem_pathComponent hγ'⟩} :=
  (isCoveringMap_referenceCylinderCoverProj γ₀).monodromy
    (Path.Homotopic.Quotient.mk (hv.componentPathOfMem hγ'))

/-- The transport along a reference cylinder is the monodromy of the reference-cylinder cover
along its backwards path of seamed paths. -/
theorem referenceCylinderCoverTransport_def (hv : IsSmoothReferenceCylinder I ψ γ γ' v)
    (hγ' : γ' ∈ pathComponent γ₀) :
    hv.referenceCylinderCoverTransport Iω Ic hγ' =
      (isCoveringMap_referenceCylinderCoverProj γ₀).monodromy
        (Path.Homotopic.Quotient.mk (hv.componentPathOfMem hγ')) :=
  (rfl)

/-- **The transport of the point of a reference cylinder is the point of the glued cylinder.**
Transporting the point of a reference cylinder `w` from `γ'` to `γ₀` along a reference cylinder
`v` from `γ` to `γ'` gives the point of the glued reference cylinder from `γ` that runs through `v`
and then through `w`. -/
@[simp]
theorem referenceCylinderCoverTransport_toReferenceCylinderCover
    (hv : IsSmoothReferenceCylinder I ψ γ γ' v) (hw : IsSmoothReferenceCylinder I ψ γ' γ₀ w) :
    hv.referenceCylinderCoverTransport Iω Ic hw.mem_pathComponent
        (hw.toReferenceCylinderCover Iω Ic) =
      (hv.rectangleTrans hw).toReferenceCylinderCover Iω Ic := by
  -- The point of `w` is the class of its backwards path of seamed paths.
  have hw' : hw.toReferenceCylinderCover Iω Ic =
      ⟨Quotient.mk'' (UniversalCover.mk _ (Path.Homotopic.Quotient.mk hw.componentPath)),
        subgroupQuotientProj_mk _ _ _⟩ :=
    Subtype.ext (by rw [coe_toReferenceCylinderCover, toUniversalCover_def])
  refine Subtype.ext ?_
  rw [referenceCylinderCoverTransport_def, hw', monodromy_subgroupQuotientProj_mk,
    coe_toReferenceCylinderCover, toUniversalCover_rectangleTrans hv hw,
    Path.Homotopic.Quotient.mk_trans]

/-- **Transport along glued reference cylinders.** The transport along the concatenation of a
reference cylinder `v` from `γ` to `γ'` and a reference cylinder `v'` from `γ'` to `γ''` is the
transport along `v'`, followed by the transport along `v`. -/
theorem referenceCylinderCoverTransport_rectangleTrans {γ'' : SeamedPath ψ} {v' : ℝ × ℝ → M}
    (hv : IsSmoothReferenceCylinder I ψ γ γ' v) (hv' : IsSmoothReferenceCylinder I ψ γ' γ'' v')
    (hγ'' : γ'' ∈ pathComponent γ₀) (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ'', hγ''⟩}) :
    (hv.rectangleTrans hv').referenceCylinderCoverTransport Iω Ic hγ'' e =
      hv.referenceCylinderCoverTransport Iω Ic (hv'.mem_pathComponent_of_mem_pathComponent hγ'')
        (hv'.referenceCylinderCoverTransport Iω Ic hγ'' e) := by
  rw [referenceCylinderCoverTransport_def, mk_componentPathOfMem_rectangleTrans,
    Path.Homotopic.Quotient.mk_trans]
  exact IsCoveringMap.monodromy_trans_apply _ _ _ e

/-- **The transport commutes with the deck action of the period group**: transporting the
translate of a point by a class `g` of the period group gives the translate by `g` of its
transport. -/
@[simp]
theorem referenceCylinderCoverTransport_vadd (hv : IsSmoothReferenceCylinder I ψ γ γ' v)
    (hγ' : γ' ∈ pathComponent γ₀) (g : seamedPeriodGroup γ₀ Iω Ic)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ', hγ'⟩}) :
    hv.referenceCylinderCoverTransport Iω Ic hγ' (g +ᵥ e) =
      g +ᵥ hv.referenceCylinderCoverTransport Iω Ic hγ' e := by
  -- On each fibre, translating by `g` is the action of the deck transformation of `g`.
  have hdeck {x : pathComponent γ₀} (e' : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {x}) :
      g +ᵥ e' = referenceCylinderCoverDeckEquiv γ₀ Iω Ic (Multiplicative.ofAdd g) • e' :=
    Subtype.ext ((ReferenceCylinderCover.coe_vadd_fiber γ₀ g e').trans
      ((ReferenceCylinderCover.vadd_def γ₀ g e').trans (deck.fiber_smul_coe _ e').symm))
  rw [hdeck, hdeck, referenceCylinderCoverTransport_def, Deck.monodromy_smul]

end Transport

/-! ### The energy identity on the reference-cylinder cover -/

section Energy

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  {γ γ' γ₀ : SeamedPath φ.toHomeomorph.symm} {u r r' : ℝ × ℝ → M} {a b : ℝ}
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)

/-- **The action shift of the transport along a reference cylinder.** Let `v` be a smooth reference
cylinder from `γ` to `γ'`, and `r`, `r'` smooth reference cylinders from `γ` and `γ'` to `γ₀`. For
every point `e` of the fibre over `γ'` and Hamiltonians `H` and `H'`, the action `A_H` of the
transport `T e` along `v` minus the action `A_{H'}(e)` is the action `A_H` measured against the
glued cylinder `v # r'` minus the action `A_{H'}` measured against `r'`. -/
theorem referenceCylinderCoverAction_referenceCylinderCoverTransport_sub
    {v : ℝ × ℝ → M} (hv : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ' v)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r') (H H' : ℝ → M → ℝ)
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ', hr'.mem_pathComponent⟩}) :
    hr.referenceCylinderCoverAction hσ hσc Ic H
        (hv.referenceCylinderCoverTransport _ Ic hr'.mem_pathComponent e) -
      hr'.referenceCylinderCoverAction hσ hσc Ic H' e =
        cylinderAction σ.val H (rectangleTrans v r') - cylinderAction σ.val H' r' := by
  -- Both actions shift by the area of `e -ᵥ [r']`, so it suffices to take for `e` the point of
  -- `r'`, whose transport is the point of the glued cylinder.
  rw [← vsub_vadd e (hr'.toReferenceCylinderCover _ Ic), referenceCylinderCoverTransport_vadd,
    referenceCylinderCoverAction_vadd, referenceCylinderCoverAction_vadd,
    referenceCylinderCoverTransport_toReferenceCylinderCover,
    referenceCylinderCoverAction_toReferenceCylinderCover,
    referenceCylinderCoverAction_toReferenceCylinderCover]
  ring

/-- **The energy of a seamed strip on the reference-cylinder cover.** Let `σ` be a nondegenerate
closed two-form preserved by `φ`, `G_z`, `z = (s, t)`, a `C¹` family of Hamiltonians, and
`u : ℝ × ℝ → M` smooth with the seam relation `u (s, t + 1) = φ⁻¹ (u (s, t))`, running from the
seamed path `γ = u (a, ·)` to `γ' = u (b, ·)`. Let `T` be the transport of the reference-cylinder
cover along `u` restricted to `[a, b] × ℝ`, from the fibre over `γ'` to the fibre over `γ`. Then
for every point `e` of the fibre over `γ'`, the Floer energy of `u` over `[a, b] × [0, 1]` for the
perturbation `K = G_z dt` is `A_{G(b, ·)}(e) - A_{G(a, ·)}(T e)` plus the integral of the
curvature `∂_s G` along `u`, for the actions on the fibres over `γ` and over `γ'`, defined from any
smooth reference cylinders `r` and `r'` to `γ₀`. -/
theorem integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub_add_integral
    (hω : σ.IsNondegenerate) {G : ℝ × ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hab : a ≤ b)
    (h₀ : ∀ t : unitInterval, u (a, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (b, t) = γ'.val t)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r')
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ', hr'.mem_pathComponent⟩}) :
    ∫ z in Icc a b ×ˢ Icc 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      hr'.referenceCylinderCoverAction hσ hσc Ic (fun t ↦ G (b, t)) e -
        hr.referenceCylinderCoverAction hσ hσc Ic (fun t ↦ G (a, t))
          (referenceCylinderCoverTransport _ Ic
            (isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁)
            hr'.mem_pathComponent e) +
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hv := isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁
  have h := referenceCylinderCoverAction_referenceCylinderCoverTransport_sub hσ hσc Ic hv hr hr'
    (fun t ↦ G (a, t)) (fun t ↦ G (b, t)) e
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub_add_integral hG (hu.of_le (by simp))
    hab (hr'.contMDiff.of_le (by simp)) (hr'.apply_zero_eq_of_comp_prodMap_affine hu hseam h₀ h₁)]
  linarith

/-- **The energy of a seamed strip is the increase of the action on the reference-cylinder
cover.** Under the hypotheses of
`integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub_add_integral`,
for a `C¹` time-dependent Hamiltonian `H` and the cylindrical perturbation `K = H_t dt`, the Floer
energy of `u` over `[a, b] × [0, 1]` is `A_H(e) - A_H(T e)` for every point `e` of the fibre over
the output path `γ'`. -/
theorem integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub
    (hω : σ.IsNondegenerate) {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hab : a ≤ b)
    (h₀ : ∀ t : unitInterval, u (a, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (b, t) = γ'.val t)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r')
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ', hr'.mem_pathComponent⟩}) :
    ∫ z in Icc a b ×ˢ Icc 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      hr'.referenceCylinderCoverAction hσ hσc Ic H e -
        hr.referenceCylinderCoverAction hσ hσc Ic H
          (referenceCylinderCoverTransport _ Ic
            (isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁)
            hr'.mem_pathComponent e) := by
  rw [integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub_add_integral hσ hσc Ic hω
    (Floer.contMDiff_uncurry_comp_snd hH) hu hseam hab h₀ h₁ hr hr' e]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- **The action estimate on the reference-cylinder cover along a seamed Floer strip for an
`s`-dependent perturbation.** Under the hypotheses of
`integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub_add_integral`,
if `u` solves the Floer equation `∂_s u + J (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]` for
almost complex structures `J z` on `T_{u z} M` tamed by `σ`, then the action `A_{G(a, ·)}(T e)` of
the lift of the input end is at most the action `A_{G(b, ·)}(e)` of a lift `e` of the output end
plus the integral of `∂_s G` along `u`. -/
theorem referenceCylinderCoverAction_le_referenceCylinderCoverAction_add_setIntegral_fderiv
    (hω : σ.IsNondegenerate) {G : ℝ × ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hab : a ≤ b)
    (h₀ : ∀ t : unitInterval, u (a, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (b, t) = γ'.val t)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r')
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ', hr'.mem_pathComponent⟩})
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (G z) (u z)) = 0) :
    hr.referenceCylinderCoverAction hσ hσc Ic (fun t ↦ G (a, t))
        (referenceCylinderCoverTransport _ Ic
          (isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁)
          hr'.mem_pathComponent e) ≤
      hr'.referenceCylinderCoverAction hσ hσc Ic (fun t ↦ G (b, t)) e +
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hv := isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁
  have h := referenceCylinderCoverAction_referenceCylinderCoverTransport_sub hσ hσc Ic hv hr hr'
    (fun t ↦ G (a, t)) (fun t ↦ G (b, t)) e
  have hle := hω.cylinderAction_le_cylinderAction_add_setIntegral_fderiv hG (hu.of_le (by simp)) hab
    (hr'.contMDiff.of_le (by simp)) (hr'.apply_zero_eq_of_comp_prodMap_affine hu hseam h₀ h₁)
    J hJ hfloer
  linarith

/-- **The action on the reference-cylinder cover increases along seamed Floer strips.** Under the
hypotheses of
`integral_floerEnergyDensity_eq_referenceCylinderCoverAction_sub`, if
`u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for almost
complex structures `J z` on `T_{u z} M` tamed by `σ`, then the action `A_H(T e)` of the lift of
the input end is at most the action `A_H(e)` of a lift `e` of the output end. -/
theorem referenceCylinderCoverAction_le_referenceCylinderCoverAction (hω : σ.IsNondegenerate)
    {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hab : a ≤ b)
    (h₀ : ∀ t : unitInterval, u (a, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (b, t) = γ'.val t)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r')
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ', hr'.mem_pathComponent⟩})
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (H z.2) (u z)) = 0) :
    hr.referenceCylinderCoverAction hσ hσc Ic H
        (referenceCylinderCoverTransport _ Ic
          (isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁)
          hr'.mem_pathComponent e) ≤
      hr'.referenceCylinderCoverAction hσ hσc Ic H e := by
  have hv := isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁
  have h := referenceCylinderCoverAction_referenceCylinderCoverTransport_sub hσ hσc Ic hv hr hr'
    H H e
  have hle := hω.cylinderAction_le_cylinderAction hH (hu.of_le (by simp)) hab
    (hr'.contMDiff.of_le (by simp)) (hr'.apply_zero_eq_of_comp_prodMap_affine hu hseam h₀ h₁)
    J hJ hfloer
  linarith

/-- **Antitone homotopies preserve the action filtration on the reference-cylinder cover.** Under
the hypotheses of
`referenceCylinderCoverAction_le_referenceCylinderCoverAction_add_setIntegral_fderiv`,
if every `s ↦ G_{(s, t)}(x)` is antitone, then the action `A_{G(a, ·)}(T e)` of the lift of the
input end is at most the action `A_{G(b, ·)}(e)` of a lift `e` of the output end. -/
theorem referenceCylinderCoverAction_le_referenceCylinderCoverAction_of_antitone
    (hω : σ.IsNondegenerate) {G : ℝ × ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hanti : ∀ t x, Antitone fun s ↦ G (s, t) x) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hab : a ≤ b)
    (h₀ : ∀ t : unitInterval, u (a, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (b, t) = γ'.val t)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r')
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ', hr'.mem_pathComponent⟩})
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (G z) (u z)) = 0) :
    hr.referenceCylinderCoverAction hσ hσc Ic (fun t ↦ G (a, t))
        (referenceCylinderCoverTransport _ Ic
          (isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁)
          hr'.mem_pathComponent e) ≤
      hr'.referenceCylinderCoverAction hσ hσc Ic (fun t ↦ G (b, t)) e := by
  have hv := isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁
  have h := referenceCylinderCoverAction_referenceCylinderCoverTransport_sub hσ hσc Ic hv hr hr'
    (fun t ↦ G (a, t)) (fun t ↦ G (b, t)) e
  have hle := hω.cylinderAction_le_cylinderAction_of_antitone hG hanti (hu.of_le (by simp)) hab
    (hr'.contMDiff.of_le (by simp)) (hr'.apply_zero_eq_of_comp_prodMap_affine hu hseam h₀ h₁)
    J hJ hfloer
  linarith

/-- **The action shift of a seamed continuation strip on the reference-cylinder cover.** Let
`H₀` and `H₁` be `C¹` time-dependent Hamiltonians with `H₁ - H₀ ≤ h` on `[0, 1]`, uniformly on the
manifold, for a function `h` integrable on `[0, 1]`. Under the hypotheses of
`referenceCylinderCoverAction_le_referenceCylinderCoverAction_add_setIntegral_fderiv`
for the continuation homotopy `G` from `H₀` to `H₁`, with `a ≤ 0` and `1 ≤ b`, the action
`A_{H₀}(T e)` of the lift of the input end is at most the action `A_{H₁}(e)` of a lift `e` of the
output end plus `∫₀¹ h`. When `H₁ ≤ H₀`, taking `h = 0` shows that seamed continuation strips
preserve the action filtration on the cover. -/
theorem
    referenceCylinderCoverAction_le_referenceCylinderCoverAction_add_of_continuationHomotopy
    (hω : σ.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ} (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (ha : a ≤ 0) (hb : 1 ≤ b)
    (h₀ : ∀ t : unitInterval, u (a, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (b, t) = γ'.val t)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r')
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ', hr'.mem_pathComponent⟩})
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (Floer.continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₁ t x - H₀ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) :
    hr.referenceCylinderCoverAction hσ hσc Ic H₀
        (referenceCylinderCoverTransport _ Ic
          (isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁)
          hr'.mem_pathComponent e) ≤
      hr'.referenceCylinderCoverAction hσ hσc Ic H₁ e + ∫ t in Icc 0 1, h t := by
  have hv := isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁
  have h := referenceCylinderCoverAction_referenceCylinderCoverTransport_sub hσ hσc Ic hv hr hr'
    H₀ H₁ e
  have hle := hω.cylinderAction_le_cylinderAction_add_of_continuationHomotopy hH₀ hH₁
    (hu.of_le (by simp)) ha hb (hr'.contMDiff.of_le (by simp))
    (hr'.apply_zero_eq_of_comp_prodMap_affine hu hseam h₀ h₁) J hJ hfloer hh hhi
  linarith

end Energy

end IsSmoothReferenceCylinder

end TauCeti.Floer
