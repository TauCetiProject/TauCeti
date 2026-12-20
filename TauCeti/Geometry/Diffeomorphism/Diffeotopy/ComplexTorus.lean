/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Complex
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Family
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus

/-!
# The identity-isotopy kernel on a complex torus

A biholomorphic automorphism of a full-lattice complex torus is smoothly isotopic to the identity
exactly when it is a translation. A homotopy fixes first homology, so the affine lift acts trivially
on every period. One nonzero period forces its multiplier to be one. Conversely, the smooth family
of translations along `t ↦ [t b]` gives a smooth translation isotopy using the general smooth-family
construction.
Every nonzero translating point therefore gives a nonidentity element of this kernel.

## Main declarations

* `ContMDiff.exists_eq_add_of_homotopic_id`: a holomorphic self-map homotopic to the identity
  is a translation.
* `Submodule.exists_diffeotopy_constVAdd`: every translation is smoothly isotopic to the identity.
* `Diffeomorph.exists_diffeotopy_iff_eq_add`: the identity-isotopy kernel consists of translations.
* `Submodule.constVAdd_ne_refl_iff`: a translation is nonidentity exactly when its
  translating point is nonzero.

## References

* Imayoshi and Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* The public Lean Low-Dimensional Topology development, `TorusAffineLift` and
  `TorusMarkedHomotopy`, for affine lifts and invariance of period displacements under homotopy.
  The proofs here use Tau Ceti's native affine classification and singular homology equivalence.
-/

public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] {n : ℕ∞ω}

/-- A holomorphic self-map of a full-lattice complex torus which is homotopic to the identity
is translation by a point of the torus. -/
theorem ContMDiff.exists_eq_add_of_homotopic_id [IsZLattice ℝ L]
    {f : C(AddAction.orbitRel.Quotient L ℂ, AddAction.orbitRel.Quotient L ℂ)}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n f) (hn : n ≠ 0)
    (h : (ContinuousMap.id _).Homotopic f) :
    ∃ p : AddAction.orbitRel.Quotient L ℂ, ∀ x, f x = x + p := by
  obtain ⟨a, b, -, hfa⟩ := hf.exists_apply_mk_eq_mul_add hn
  have hL : L ≠ ⊥ := fun hL ↦ by
    simpa [hL] using (IsZLattice.span_top (K := ℝ) (L := L))
  obtain ⟨l, hl, hl0⟩ := L.ne_bot_iff.mp hL
  let e := L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
  have hmap := f.singularHomologyMap_eq_mul_of_apply_mk_eq_mul_add hfa (e.symm ⟨l, hl⟩)
  rw [← ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 h,
    ContinuousMap.singularHomologyMap_id] at hmap
  have ha : a = 1 := mul_right_cancel₀ hl0 (by simpa [e] using hmap.symm)
  refine ⟨_root_.Quotient.mk _ b, fun x ↦ ?_⟩
  induction x using Quotient.inductionOn with | h z =>
    simpa only [ha, one_mul, L.orbitRelQuotient_mk_add] using hfa z

namespace Submodule

variable (L)

/-- Every translation of a complex torus is smoothly isotopic to the identity. -/
theorem exists_diffeotopy_constVAdd (p : AddAction.orbitRel.Quotient L ℂ) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, ℂ) ∞ (AddAction.orbitRel.Quotient L ℂ),
      ∀ x, Φ.final x = Diffeomorph.constVAdd 𝓘(ℂ) n p x := by
  obtain ⟨b, rfl⟩ := _root_.Quotient.mk_surjective p
  let f (z : ℂ) : AddAction.orbitRel.Quotient L ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
      AddAction.orbitRel.Quotient L ℂ := Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞
    (_root_.Quotient.mk (AddAction.orbitRel L ℂ) z)
  have hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℂ × AddAction.orbitRel.Quotient L ℂ ↦ f q.1 q.2) := by
    simp only [f, Diffeomorph.constVAdd_apply, vadd_eq_add]
    apply ContMDiff.add
    · exact TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff.comp contMDiff_fst
    · exact contMDiff_snd
  obtain ⟨Φ, hΦ⟩ := Diffeotopy.exists_apply_eq_of_contMDiff f hf (by simp)
    (γ := fun t : unitInterval ↦ (t : ℝ) • b)
    (contMDiff_subtypeVal_Icc.smul contMDiff_const) (fun x ↦ by
      simp [f, L.orbitRelQuotient_mk_zero])
  exact ⟨Φ, fun x ↦ by simpa [f] using hΦ (1, x)⟩

/-- A translation is nonidentity exactly when its translating point is nonzero. -/
theorem constVAdd_ne_refl_iff (p : AddAction.orbitRel.Quotient L ℂ) :
    Diffeomorph.constVAdd (M := AddAction.orbitRel.Quotient L ℂ) 𝓘(ℂ) n p ≠
      Diffeomorph.refl _ _ n ↔ p ≠ 0 := by
  rw [← Diffeomorph.constVAdd_zero (I := 𝓘(ℂ)) (n := n)
    (G := AddAction.orbitRel.Quotient L ℂ) (M := AddAction.orbitRel.Quotient L ℂ)]
  exact Diffeomorph.constVAdd_injective.ne_iff

end Submodule

/-- The biholomorphic automorphisms of a full-lattice complex torus smoothly isotopic to the
identity through diffeomorphisms are exactly the translations. -/
theorem Diffeomorph.exists_diffeotopy_iff_eq_add [IsZLattice ℝ L]
    (φ : AddAction.orbitRel.Quotient L ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ AddAction.orbitRel.Quotient L ℂ)
    (hn : n ≠ 0) :
    (∃ Φ : Diffeotopy 𝓘(ℝ, ℂ) ∞ (AddAction.orbitRel.Quotient L ℂ),
      ∀ x, Φ.final x = φ x) ↔
    ∃ p : AddAction.orbitRel.Quotient L ℂ, ∀ x, φ x = x + p := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    let f : C(AddAction.orbitRel.Quotient L ℂ, AddAction.orbitRel.Quotient L ℂ) :=
      ⟨φ, φ.continuous⟩
    have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n f := φ.contMDiff
    apply hf.exists_eq_add_of_homotopic_id hn
    have heq : (⟨Φ.final, Φ.final.continuous⟩ : C(_, _)) = f := by
      ext x
      exact hΦ x
    simpa only [heq] using Φ.continuousMap_homotopic_id_final
  · rintro ⟨p, hp⟩
    obtain ⟨Φ, hΦ⟩ := L.exists_diffeotopy_constVAdd (n := n) p
    exact ⟨Φ, fun x ↦ (hΦ x).trans (by simpa [vadd_eq_add, add_comm] using (hp x).symm)⟩
