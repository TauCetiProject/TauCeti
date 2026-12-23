/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Localized
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.VerticalFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# The period lattice of the torus bundle `T*B/Λ` of a lattice family

Let `Λ x ≤ T*_x B` be a closed lattice family on a manifold `B`
(`TauCeti.CotangentBundle.IsClosedLatticeFamily`): near every point, `Λ` is the integer span of a
frame of one-forms which are closed there. No global frame is assumed, so `Λ` may have nontrivial
monodromy. With the symplectic form descended from the canonical form of `T*B`, the projection of
the torus bundle `T*B/Λ = TauCeti.CotangentBundle.TorusBundle Λ hΛ` to `B` is a regular Lagrangian
torus fibration (`TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`), so it has
a period lattice `Λ'_b ⊆ T*_b B` at every point
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice`). This file
proves that it is the lattice family the bundle was built from:

`Λ'_b = Λ_b`

(`TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`). So `T*B/Λ` is the torus bundle of its
own period lattice. This is the general form, without a global frame, of
`TauCeti.CotangentBundle.LatticeQuotient.periodLattice_eq_closure`. Since a fibrewise
symplectomorphism preserves period lattices
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice_eq_of_comp_eq`),
distinct closed lattice families have torus bundles which are not symplectomorphic over `B`
(`TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_iff_eq`).

The proof computes the action of `T*_b B` on the fibre over `b`. On `T*B` the Hamiltonian flow of
`g ∘ π` translates each covector `p` over `x` to `p - t dg_x`
(`TauCeti.CotangentBundle.flowOf_hamiltonianVectorField_comp_proj`). The quotient map
`T*B → T*B/Λ` is a local diffeomorphism pulling the descended form back to the canonical one, so it
carries these trajectories to trajectories of the Hamiltonian flow of `g ∘ proj` on `T*B/Λ`
(`TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk`). Hence a
covector `β` at `b` acts on the fibre by `[b, p] ↦ [b, p - β]`
(`TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`), which fixes a point exactly when
`β ∈ Λ_b` (`TauCeti.CotangentBundle.TorusBundle.mk_mk_eq_mk_mk_iff`).

## Main results

* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk`: the
  Hamiltonian flow of `g ∘ proj` on `T*B/Λ` is `[x, p] ↦ [x, p - t dg_x]`.
* `TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`: a covector `β` at `b` acts on the
  fibre over `b` by `[b, p] ↦ [b, p - β]`.
* `TauCeti.CotangentBundle.TorusBundle.mem_periodLattice_iff`,
  `TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`: the period lattice of `T*B/Λ → B` at `b`
  is `Λ_b`.
* `TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_iff_eq`: the torus bundles of two closed
  lattice families are symplectomorphic over `B` exactly when the families are equal.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice `Λ ⊂ T*B` and the torus bundle `T*B/Λ`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace CotangentBundle

namespace TorusBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {B : Type*}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] {ι : Type*} [Finite ι]
  {Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}
  (hΛ : IsSmoothLatticeFamily ι Λ) (hc : IsClosedLatticeFamily ι Λ)

omit [I.Boundaryless] in
/-- **Hamiltonian flows of functions on the base of `T*B/Λ`.** If `g` is differentiable
near `x`, the Hamiltonian flow of `g ∘ proj` for the descended symplectic form moves the class
of a covector `p` over `x` to the class of `p - t dg_x` at time `t`. -/
theorem flowOf_hamiltonianVectorField_comp_proj_mk {g : B → ℝ} (z : CotangentBundle I B)
    (hg : ∀ᶠ y in 𝓝 z.proj, MDifferentiableAt I 𝓘(ℝ) g y) (t : ℝ) :
    flowOf ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) t (mk hΛ z) =
      mk hΛ ⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ := by
  have hσ := (isSymplectic_symplecticForm hΛ hc).isNondegenerate
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) z.proj (0 : ℝ)
    (mvfderiv I g z.proj)
  have hd := f.contMDiff.mdifferentiable (by simp)
  rw [(isLagrangianTorusFibration_proj hΛ hc).flowOf_hamiltonianVectorField_comp_eq
    (g := g) (by rwa [proj_mk]) (.of_forall hd) (by rw [proj_mk]; exact hf.symm), ← hf]
  have hgπ (s : ℝ) : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) 2 (f ∘ proj hΛ)
      (mk hΛ ⟨z.proj, z.snd - s • mvfderiv I f z.proj⟩) :=
    (f.contMDiff.of_le (by simp) _).comp_of_eq
      ((contMDiff_proj hΛ).of_le (by simp)).contMDiffAt (proj_mk hΛ _)
  -- The vertical line through `z` is a trajectory upstairs, and the quotient map carries it to a
  -- trajectory of the descended Hamiltonian vector field.
  have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj (M := B)
    (hd _) z.snd
  rw [← congrArg (f ∘ ·) (proj_comp_mk hΛ)] at hγ
  have hγ' := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := B)).isNondegenerate
    |>.isMIntegralCurve_comp_hamiltonianVectorField hσ (contMDiff_mk hΛ)
      (mpullback_mk_symplecticForm hΛ hc)
    (fun s ↦ by
      obtain ⟨e, he⟩ := (isLocalDiffeomorph_mk hΛ).isInvertible_mfderiv (by simp)
        (⟨z.proj, z.snd - s • mvfderiv I f z.proj⟩ : CotangentBundle I B)
      rw [← he]
      exact e.surjective)
    (fun s ↦ (hgπ s).mdifferentiableAt (by simp)) hγ
  have h := flowOf_eq_of_isMIntegralCurve (fun s ↦
    SmoothTwoForm.contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp)
      (hσ.isInvertible_flat _) (by rw [one_add_one_eq_two]; exact hgπ s)) hγ' t
  simpa using h

/-- **The action of `T*_b B` on a fibre of `T*B/Λ`.** A covector `β` at `b` acts on the fibre of
`T*B/Λ → B` over `b` by `[b, p] ↦ [b, p - β]`: this is the time-one map of the Hamiltonian flow of
`g ∘ proj` for any `g` differentiable near `b` with `dg_b = β`. -/
@[simp]
theorem coe_fiberAction_mk {b : B} (β p : E →L[ℝ] ℝ) (hp : mk hΛ ⟨b, p⟩ ∈ proj hΛ ⁻¹' {b}) :
    ((isLagrangianTorusFibration_proj hΛ hc).fiberAction
        (isSymplectic_symplecticForm hΛ hc).isClosed b β ⟨mk hΛ ⟨b, p⟩, hp⟩ :
          TorusBundle Λ hΛ) =
      mk hΛ ⟨b, p - β⟩ := by
  obtain ⟨g, -, hgβ⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b (0 : ℝ) β
  rw [(isLagrangianTorusFibration_proj hΛ hc).coe_fiberAction_eq_flowOf _ b
      (.of_forall (g.contMDiff.mdifferentiable (by simp))) hgβ,
    flowOf_hamiltonianVectorField_comp_proj_mk hΛ hc _
      (.of_forall (g.contMDiff.mdifferentiable (by simp))),
    one_smul]
  exact congrArg (fun q : E →L[ℝ] ℝ ↦ mk hΛ ⟨b, p - q⟩) hgβ

/-- **The period lattice of `T*B/Λ` is `Λ`.** A covector at `b` lies in the period lattice of the
fibration `T*B/Λ → B` exactly when it lies in `Λ_b`. -/
theorem mem_periodLattice_iff (b : B) {β : E →L[ℝ] ℝ} :
    β ∈ (isLagrangianTorusFibration_proj hΛ hc).periodLattice
        (isSymplectic_symplecticForm hΛ hc).isClosed b ↔ β ∈ Λ b := by
  have hp : mk hΛ ⟨b, 0⟩ ∈ proj hΛ ⁻¹' {b} := proj_mk hΛ _
  -- `β` lies in the period lattice exactly when it fixes the class of the zero covector.
  refine ((isLagrangianTorusFibration_proj hΛ hc).mem_periodLattice_iff_fiberAction_eq _ b
    ⟨_, hp⟩).trans <| (Subtype.ext_iff.trans <|
      Eq.congr_left (coe_fiberAction_mk hΛ hc β 0 hp)).trans <| (mk_mk_eq_mk_mk_iff hΛ).trans ?_
  -- Read `β` in the cotangent space `T*_b B`, where the subgroup `Λ b` lives.
  have h (q : TangentSpace I b →L[ℝ] ℝ) : 0 - q - 0 ∈ Λ b ↔ q ∈ Λ b := by
    rw [sub_zero, zero_sub, neg_mem_iff]
  exact h β

/-- **The period lattice of `T*B/Λ` is `Λ`**: the torus bundle of a closed lattice family is the
torus bundle of its own period lattice. -/
@[simp]
theorem periodLattice_eq (b : B) :
    (isLagrangianTorusFibration_proj hΛ hc).periodLattice
        (isSymplectic_symplecticForm hΛ hc).isClosed b = Λ b :=
  AddSubgroup.ext fun _ ↦ mem_periodLattice_iff hΛ hc b

variable {Λ' : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}
  (hΛ' : IsSmoothLatticeFamily ι Λ') (hc' : IsClosedLatticeFamily ι Λ')

/-- **Torus bundles classify closed lattice families.** The torus bundles `T*B/Λ` and `T*B/Λ'` of
two closed lattice families are symplectomorphic over `B` exactly when `Λ = Λ'`: a fibrewise
symplectomorphism preserves period lattices, and the period lattice of a torus bundle recovers its
lattice family. -/
theorem exists_diffeomorph_iff_eq :
    (∃ Ψ : TorusBundle Λ hΛ ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
          TorusBundle Λ' hΛ',
        (∀ y, proj hΛ' (Ψ y) = proj hΛ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff (symplecticForm hΛ' hc') = symplecticForm hΛ hc) ↔
      Λ = Λ' := by
  refine ⟨fun ⟨Ψ, hΨπ, hΨσ⟩ ↦ funext fun b ↦ (periodLattice_eq hΛ hc b).symm.trans <|
    (((isLagrangianTorusFibration_proj hΛ hc).periodLattice_eq_of_diffeomorph
      (isSymplectic_symplecticForm hΛ hc).isClosed (isSymplectic_symplecticForm hΛ' hc').isClosed
      Ψ hΨσ (funext hΨπ) (isLagrangianTorusFibration_proj hΛ' hc') b).symm.trans
        (periodLattice_eq hΛ' hc' b)), ?_⟩
  rintro rfl
  exact ⟨Diffeomorph.refl _ _ _, fun _ ↦ rfl, LinearMap.congr_fun SmoothForm.mpullback_id _⟩

end TorusBundle

end CotangentBundle

end TauCeti
