/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Geometry.Manifold.Instances.OnePoint.PSLAction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The biholomorphism group of the Riemann sphere is `PSL(2, ℂ)`

The Möbius action of `PSL(2, ℂ)` on the Riemann sphere `OnePoint ℂ` is jointly holomorphic
(`OnePoint.instContMDiffSMulPSL`), so it is a continuous homomorphism from `PSL(2, ℂ)` to the
group of biholomorphisms `OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ`, for the weak Whitney (`C^n`)
topology on the latter (`Diffeomorph.smulContinuousMonoidHom`). This file shows that, for every
order `n ≠ 0`, this homomorphism is an isomorphism of topological groups
(`OnePoint.pslContinuousMulEquivDiffeomorph`):

* it is injective because the action is faithful;
* it is surjective because every biholomorphism of the Riemann sphere is a Möbius transformation
  (`Diffeomorph.exists_coe_eq_smul`) given by an element of `GL(2, ℂ)`, and every such element
  acts as an element of `PSL(2, ℂ)` (`Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul`);
* its inverse is continuous because a biholomorphism `f` corresponds to the unique element of
  `PSL(2, ℂ)` carrying `(0, 1, ∞)` to `(f 0, f 1, f ∞)`, which depends continuously on that
  triple (`OnePoint.continuous_of_psl_smul_eq`), while evaluation at a point is continuous on
  diffeomorphisms (`Diffeomorph.continuous_eval_const`).

The isomorphism is equivariant for the actions on the sphere, so it carries the subgroup of
`PSL(2, ℂ)` fixing a set of points onto the biholomorphisms fixing that set
(`OnePoint.map_fixingSubgroup_pslContinuousMulEquivDiffeomorph`), and the stabilizer of a point
onto the stabilizer of that point (`OnePoint.map_stabilizer_pslContinuousMulEquivDiffeomorph`).
These identify the reparametrization groups of marked genus-zero domains with the explicit
stabilizers of `PSL(2, ℂ)` computed in `TauCeti.Geometry.Manifold.Instances.OnePoint.Stabilizer`.

## Main definitions

* `OnePoint.pslContinuousMulEquivDiffeomorph`: for `n ≠ 0`, the isomorphism of topological groups
  from `PSL(2, ℂ)` to the `C^n` biholomorphisms of the Riemann sphere, sending `g` to
  `x ↦ g • x`.

## Main results

* `OnePoint.pslContinuousMulEquivDiffeomorph_apply_apply` and
  `OnePoint.pslContinuousMulEquivDiffeomorph_symm_smul`: the isomorphism and its inverse are
  characterized by the action on the sphere.
* `OnePoint.pslContinuousMulEquivDiffeomorph_symm_eq_iff`: a biholomorphism corresponds to the
  unique element of `PSL(2, ℂ)` agreeing with it at `0`, `1` and `∞`.
* `OnePoint.map_fixingSubgroup_pslContinuousMulEquivDiffeomorph` and
  `OnePoint.map_stabilizer_pslContinuousMulEquivDiffeomorph`: fixing subgroups and point
  stabilizers correspond.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations are the automorphisms of the Riemann sphere).
-/

public section

open Function MulAction
open scoped Manifold MatrixGroups TauCeti.DiffeomorphWeakWhitney

namespace OnePoint

variable {n : WithTop ℕ∞}

/-- **The biholomorphism group of the Riemann sphere is `PSL(2, ℂ)`**, as a topological group. For
every order `n ≠ 0`, the Möbius action sends `g ∈ PSL(2, ℂ)` to the biholomorphism `x ↦ g • x` of
`OnePoint ℂ`, and this is an isomorphism of topological groups from `PSL(2, ℂ)` to the `C^n`
self-diffeomorphisms of the Riemann sphere over `ℂ`, with the weak Whitney (`C^n`) topology. -/
noncomputable def pslContinuousMulEquivDiffeomorph (hn : n ≠ 0) :
    PSL(2, ℂ) ≃ₜ* (OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  let φ := Diffeomorph.smulContinuousMonoidHom 𝓘(ℂ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
    𝓘(ℂ) n PSL(2, ℂ) (OnePoint ℂ)
  have hφ (g : PSL(2, ℂ)) (x : OnePoint ℂ) : φ g x = g • x :=
    Diffeomorph.smulContinuousMonoidHom_apply_apply g x
  -- Injective by faithfulness, surjective since every biholomorphism is a Möbius map.
  have hbij : Bijective φ := by
    refine ⟨fun g h hgh ↦ FaithfulSMul.eq_of_smul_eq_smul (α := OnePoint ℂ) fun x ↦ ?_,
      fun f ↦ ?_⟩
    · rw [← hφ, ← hφ, hgh]
    obtain ⟨g, hg⟩ := f.exists_coe_eq_smul hn
    obtain ⟨h, hh⟩ := g.exists_psl_forall_smul_eq_smul
    exact ⟨h, Diffeomorph.ext fun x ↦ by rw [hφ, hh, hg]⟩
  let e := MulEquiv.ofBijective φ hbij
  { e with
    continuous_toFun := φ.continuous
    -- The inverse is the element of `PSL(2, ℂ)` moving `(0, 1, ∞)` to its images.
    continuous_invFun := continuous_of_psl_smul_eq (zeroOneInftyDistinctTriples ℂ)
      (continuous_pi fun i ↦ Diffeomorph.continuous_eval_const _) fun f _ ↦ by
        rw [← hφ]
        exact DFunLike.congr_fun
          (MulEquiv.ofBijective_apply_symm_apply (n := f) φ.toMonoidHom hbij) _ }

/-- The isomorphism `OnePoint.pslContinuousMulEquivDiffeomorph` sends `g` to the Möbius
transformation `x ↦ g • x`. -/
@[simp]
theorem pslContinuousMulEquivDiffeomorph_apply_apply (hn : n ≠ 0) (g : PSL(2, ℂ))
    (x : OnePoint ℂ) : pslContinuousMulEquivDiffeomorph hn g x = g • x :=
  Diffeomorph.smulContinuousMonoidHom_apply_apply g x

/-- The inverse of `OnePoint.pslContinuousMulEquivDiffeomorph` sends a biholomorphism `f` to the
element of `PSL(2, ℂ)` acting on the Riemann sphere as `f`. -/
@[simp]
theorem pslContinuousMulEquivDiffeomorph_symm_smul (hn : n ≠ 0)
    (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (x : OnePoint ℂ) :
    (pslContinuousMulEquivDiffeomorph hn).symm f • x = f x := by
  rw [← pslContinuousMulEquivDiffeomorph_apply_apply hn, ContinuousMulEquiv.apply_symm_apply]

/-- **Normalization at three points.** A biholomorphism `f` of the Riemann sphere corresponds to
`g ∈ PSL(2, ℂ)` exactly when `g` agrees with `f` at `0`, `1` and `∞`. -/
theorem pslContinuousMulEquivDiffeomorph_symm_eq_iff (hn : n ≠ 0)
    (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (g : PSL(2, ℂ)) :
    (pslContinuousMulEquivDiffeomorph hn).symm f = g ↔
      g • ((0 : ℂ) : OnePoint ℂ) = f (0 : ℂ) ∧ g • ((1 : ℂ) : OnePoint ℂ) = f (1 : ℂ) ∧
        g • ∞ = f ∞ := by
  refine ⟨?_, fun ⟨h0, h1, hinf⟩ ↦ ?_⟩
  · rintro rfl
    simp
  · -- Both elements carry `(0, 1, ∞)` to the same triple, so they agree by sharp transitivity.
    have hinj : Injective ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] :=
      coe_zeroOneInftyDistinctTriples (𝕜 := ℂ) ▸
        mem_distinctTriples.1 (zeroOneInftyDistinctTriples ℂ).property
    refine (existsUnique_psl_smul_eq_of_injective hinj
      ((MulAction.injective g).comp hinj)).unique (funext fun i ↦ ?_) rfl
    fin_cases i <;> simp [h0, h1, hinf]

/-- **Fixing subgroups correspond.** The isomorphism `OnePoint.pslContinuousMulEquivDiffeomorph`
carries the elements of `PSL(2, ℂ)` fixing every point of a set `s` onto the biholomorphisms of the
Riemann sphere fixing every point of `s`. -/
theorem map_fixingSubgroup_pslContinuousMulEquivDiffeomorph (hn : n ≠ 0) (s : Set (OnePoint ℂ)) :
    (fixingSubgroup PSL(2, ℂ) s).map (pslContinuousMulEquivDiffeomorph hn).toMulEquiv =
      Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := n) s := by
  ext f
  simp only [Subgroup.mem_map, mem_fixingSubgroup_iff, Diffeomorph.smul_def]
  refine ⟨?_, fun hf ↦ ⟨(pslContinuousMulEquivDiffeomorph hn).symm f,
    fun x hx ↦ by simpa using hf x hx, by simp⟩⟩
  rintro ⟨g, hg, rfl⟩ x hx
  simpa using hg x hx

/-- **Point stabilizers correspond.** The isomorphism `OnePoint.pslContinuousMulEquivDiffeomorph`
carries the stabilizer of a point `x` in `PSL(2, ℂ)` onto the biholomorphisms of the Riemann sphere
fixing `x`. -/
theorem map_stabilizer_pslContinuousMulEquivDiffeomorph (hn : n ≠ 0) (x : OnePoint ℂ) :
    (stabilizer PSL(2, ℂ) x).map (pslContinuousMulEquivDiffeomorph hn).toMulEquiv =
      stabilizer (OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) x := by
  ext f
  simp only [Subgroup.mem_map, mem_stabilizer_iff]
  refine ⟨?_, fun hf ↦ ⟨(pslContinuousMulEquivDiffeomorph hn).symm f, by simpa using hf, by simp⟩⟩
  rintro ⟨g, hg, rfl⟩
  simpa using hg

end OnePoint
