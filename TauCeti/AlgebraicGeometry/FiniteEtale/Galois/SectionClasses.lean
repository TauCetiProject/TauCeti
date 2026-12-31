/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ArithmeticExactSequence
public import TauCeti.Topology.Algebra.GroupExtension.SectionClasses
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Clopen

/-!
# Conjugacy classes of Galois sections and the section map of rational points

Let `X` be a quasi-compact quasi-separated scheme over a field `k`, let `K` be a separably closed
algebraic extension of `k` such that `X_K = X ×_k K` is connected, and let `x` be a geometric point
of `X_K`. The arithmetic fundamental group sequence

`1 → π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x) → 1`

(`TauCeti.FiniteEtaleScheme.arithmeticExactSequence`) is an extension of topological groups,
`TauCeti.FiniteEtaleScheme.arithmeticExtension`. A *Galois section* is a continuous homomorphic
section of its projection `π₁(X, x) → π₁(Spec k, x)`; the geometric fundamental group `π₁(X_K, x)`
acts on Galois sections by conjugation, and the set of orbits is
`TauCeti.FiniteEtaleScheme.SectionClasses`, often written `Sect(X/k)`. Equivalently,
`Sect(X/k)` is the set of orbits of the whole group `π₁(X, x)` acting by conjugation on both sides
(`GroupExtension.ContinuousConjClasses.equivOrbitRelQuotient`).

A `k`-rational point `a` of `X` together with an étale path `γ` in `X_K` from the geometric point
`a_K` over `a` to `x` gives the Galois section `s_a`
(`TauCeti.FiniteEtaleScheme.rationalPointSection`). Changing `γ` conjugates `s_a` by an element
of `π₁(X_K, x)`, and such paths exist as `X_K` is connected, so the class of `s_a` depends only on
`a`. This is the *section map* of rational points

`κ_X : X(k) → Sect(X/k)`, `a ↦ [s_a]`,

`TauCeti.FiniteEtaleScheme.sectionClass`. Grothendieck's section conjecture predicts that it is a
bijection for a proper hyperbolic curve over a number field.

Fixing a reference Galois section `s₀`, a section `s` has the difference cocycle
`σ ↦ s σ * (s₀ σ)⁻¹` with values in `π₁(X_K, x)`, for the action of `π₁(Spec k, x)` by conjugation
through `s₀`. This identifies `Sect(X/k)` with the continuous nonabelian cohomology
`H¹(π₁(Spec k, x), π₁(X_K, x))` (`TauCeti.FiniteEtaleScheme.sectionClassesEquivH1`), the class
of `s₀` going to the base point. Taking for `s₀` the section `s_b` of a reference rational point
`b`, `κ_X(a)` is the class of the difference cocycle of `s_a` and `s_b`, and `κ_X(b)` is the base
point.

## Main definitions

* `TauCeti.FiniteEtaleScheme.arithmeticExtension`: the arithmetic fundamental group sequence as a
  group extension.
* `TauCeti.FiniteEtaleScheme.SectionClasses`: the conjugacy classes `Sect(X/k)` of Galois
  sections.
* `TauCeti.FiniteEtaleScheme.rationalPointSplitting`: the Galois section of a rational point and
  an étale path, as a splitting of `arithmeticExtension`.
* `TauCeti.FiniteEtaleScheme.rationalPointPathSplitting`: the same for an étale path in `X`
  from any geometric point over the rational point.
* `TauCeti.FiniteEtaleScheme.sectionClass`: the section map `κ_X : X(k) → Sect(X/k)`.
* `TauCeti.FiniteEtaleScheme.sectionClassesEquivH1`: the bijection of `Sect(X/k)` with nonabelian
  `H¹` given by a reference Galois section.

## Main results

* `TauCeti.FiniteEtaleScheme.sectionClass_eq_mk`: the class of a rational point is the class of
  its Galois section for any étale path in `X_K`, and
  `TauCeti.FiniteEtaleScheme.sectionClass_eq_mk_rationalPointPathSplitting`: also for any étale
  path in `X`.
* `TauCeti.FiniteEtaleScheme.sectionClass_eq_sectionClass_iff`: two rational points have the same
  class exactly when their Galois sections are conjugate by the geometric fundamental group.
* `TauCeti.FiniteEtaleScheme.SectionClasses.eq_sectionClass_of_isIso`: `Sect(Spec k/k)` has exactly
  one element (`TauCeti.FiniteEtaleScheme.SectionClasses.instUniqueOfIsIso`).
* `TauCeti.FiniteEtaleScheme.sectionClassesEquivH1_sectionClass`: under the bijection with `H¹`
  given by the section of a reference rational point, the class of a rational point is the class
  of its difference cocycle with the reference section, and the class of the reference point is
  the base point
  (`TauCeti.FiniteEtaleScheme.sectionClassesEquivH1_sectionClass_self`).

## References

* A. Grothendieck, *Brief an G. Faltings*, 1983, in *Geometric Galois Actions 1*, London Math.
  Soc. Lecture Note Ser. **242** (1997).
* J. Stix, *Rational points and arithmetic of fundamental groups*, Lecture Notes in Math.
  **2054**, Springer, 2013, §§1.1, 2.1.
* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1, Proposition 1.
-/

public section

open CategoryTheory AlgebraicGeometry GroupExtension

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {k K : Type u} [Field k] [Field K] [IsSepClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K] {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  (p : X ⟶ Spec (.of k)) [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') (hy : x' ≫ p = y)

/-- **The arithmetic fundamental group sequence as a group extension**
`1 → π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x) → 1`, for `X` quasi-compact and quasi-separated over
`k` and `X_K` connected. -/
noncomputable def arithmeticExtension :
    GroupExtension (Aut (fiber x)) (Aut (fiber x')) (Aut (fiber y)) :=
  (arithmeticExactSequence p hx hy).toGroupExtension

@[simp]
theorem arithmeticExtension_inl :
    (arithmeticExtension p hx hy).inl =
      (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx).toMonoidHom :=
  (arithmeticExactSequence p hx hy).toGroupExtension_inl

@[simp]
theorem arithmeticExtension_rightHom :
    (arithmeticExtension p hx hy).rightHom = (mapAutFiber p hy).toMonoidHom :=
  (arithmeticExactSequence p hx hy).toGroupExtension_rightHom

/-- The inclusion of `arithmeticExtension` is the homomorphism induced by `X_K ⟶ X`. -/
theorem arithmeticExtension_inl_apply (σ : Aut (fiber x)) :
    (arithmeticExtension p hx hy).inl σ =
      mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx σ := by
  simp

/-- The projection of `arithmeticExtension` is the homomorphism induced by `X ⟶ Spec k`. -/
theorem arithmeticExtension_rightHom_apply (σ : Aut (fiber x')) :
    (arithmeticExtension p hx hy).rightHom σ = mapAutFiber p hy σ := by
  simp

/-- The inclusion of the geometric fundamental group is inducing: `π₁(X_K, x)` carries the subspace
topology. -/
theorem isInducing_arithmeticExtension_inl :
    Topology.IsInducing (arithmeticExtension p hx hy).inl := by
  rw [arithmeticExtension_inl]
  exact (arithmeticExactSequence p hx hy).isClosedEmbedding.isInducing

/-- **The conjugacy classes of Galois sections** `Sect(X/k)`: the continuous sections of
`π₁(X, x) → π₁(Spec k, x)`, up to conjugation by the geometric fundamental group `π₁(X_K, x)`. -/
abbrev SectionClasses :=
  (arithmeticExtension p hx hy).ContinuousConjClasses

variable (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _)

/-- **The Galois section of a rational point** `a`, given an étale path `γ` in `X_K` from the
geometric point `a_K` over `a` to `x`, as a splitting of the arithmetic fundamental group
sequence. Its underlying homomorphism is `TauCeti.FiniteEtaleScheme.rationalPointSection`. -/
noncomputable def rationalPointSplitting
    (γ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    (arithmeticExtension p hx hy).Splitting where
  toMonoidHom := (rationalPointSection p (Spec.algebraMap k K) a ha hx hy γ).toMonoidHom
  rightInverse_rightHom σ := by simp

@[simp]
theorem coe_rationalPointSplitting
    (γ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    ⇑(rationalPointSplitting p hx hy a ha γ) =
      rationalPointSection p (Spec.algebraMap k K) a ha hx hy γ :=
  (rfl)

theorem continuous_rationalPointSplitting
    (γ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    Continuous (rationalPointSplitting p hx hy a ha γ) := by
  rw [coe_rationalPointSplitting]
  exact (rationalPointSection p _ a ha hx hy γ).continuous

/-- Changing the étale path conjugates the Galois section of a rational point by an element of
the geometric fundamental group. -/
theorem isConj_rationalPointSplitting
    (γ γ' : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    (arithmeticExtension p hx hy).IsConj (rationalPointSplitting p hx hy a ha γ')
      (rationalPointSplitting p hx hy a ha γ) :=
  ⟨.of (γ.symm ≪≫ γ'), funext fun σ ↦ by
    simpa using rationalPointSection_eq_conj p _ a ha hx hy γ γ' σ⟩

/-- **The section map of rational points** `κ_X : X(k) → Sect(X/k)`: the class of the Galois
section of the rational point `a`, for any étale path in `X_K` from `a_K` to `x`
(`TauCeti.FiniteEtaleScheme.sectionClass_eq_mk`). -/
noncomputable def sectionClass : SectionClasses p hx hy :=
  ContinuousConjClasses.mk
    (rationalPointSplitting p hx hy a ha (nonempty_fiber_iso _ x).some)
    (continuous_rationalPointSplitting p hx hy a ha _)

/-- The class of a rational point is the class of its Galois section for any étale path. -/
theorem sectionClass_eq_mk
    (γ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    sectionClass p hx hy a ha =
      ContinuousConjClasses.mk (rationalPointSplitting p hx hy a ha γ)
        (continuous_rationalPointSplitting p hx hy a ha γ) :=
  ContinuousConjClasses.mk_eq_mk_iff.2 (isConj_rationalPointSplitting p hx hy a ha γ _)

section RationalPointPathSplitting

variable {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {y₀ : Spec (.of Ω₀) ⟶ Spec (.of k)}
  {x₀ : Spec (.of Ω₀) ⟶ X} (hs : y₀ ≫ a = x₀) (hf : x₀ ≫ p = y₀)

/-- **The Galois section of a rational point** `a`, given an étale path `γ` in `X` from any
geometric point over `a` to the base point. In `TauCeti.FiniteEtaleScheme.rationalPointSplitting`
the path is the image of a path in `X_K`. -/
noncomputable def rationalPointPathSplitting (γ : fiber x₀ ≅ fiber x') :
    (arithmeticExtension p hx hy).Splitting where
  toMonoidHom := (mapAutFiberSection p a hs hf hy γ).toMonoidHom
  rightInverse_rightHom σ := by simp [ha]

@[simp]
theorem coe_rationalPointPathSplitting (γ : fiber x₀ ≅ fiber x') :
    ⇑(rationalPointPathSplitting p hx hy a ha hs hf γ) = mapAutFiberSection p a hs hf hy γ :=
  (rfl)

theorem continuous_rationalPointPathSplitting (γ : fiber x₀ ≅ fiber x') :
    Continuous (rationalPointPathSplitting p hx hy a ha hs hf γ) := by
  rw [coe_rationalPointPathSplitting]
  exact (mapAutFiberSection p a hs hf hy γ).continuous

/-- **The class of a rational point is the class of its Galois section for any étale path in `X`**
from any geometric point over `a` to the base point. -/
theorem sectionClass_eq_mk_rationalPointPathSplitting (γ : fiber x₀ ≅ fiber x') :
    sectionClass p hx hy a ha =
      ContinuousConjClasses.mk (rationalPointPathSplitting p hx hy a ha hs hf γ)
        (continuous_rationalPointPathSplitting p hx hy a ha hs hf γ) := by
  obtain ⟨α⟩ := nonempty_fiber_iso (Limits.pullbackSection p (Spec.algebraMap k K)
    (Spec.algebraMap k K ≫ a) (by rw [Category.assoc, ha, Category.comp_id])) x
  obtain ⟨β⟩ := nonempty_fiber_iso y₀ (Spec.algebraMap k K)
  rw [sectionClass_eq_mk p hx hy a ha α, ContinuousConjClasses.mk_eq_mk_iff,
    ← Splitting.mem_orbit_iff_isConj]
  -- Move the image `α'` of `α` in `X` to the point `y₀` along `β`, and compare with `γ`.
  let α' := mapFiberIso (Limits.pullback.fst p (Spec.algebraMap k K))
    (Limits.pullbackSection_fst p _ _ _) hx α
  let γ' := mapFiberIso a hs rfl β ≪≫ α'
  refine ⟨.of (γ.symm ≪≫ γ'), DFunLike.ext _ _ fun σ ↦ ?_⟩
  have h := mapAutFiberSection_trans p a rfl
    (by rw [Category.assoc, ha, Category.comp_id]) hy ha hs hf β α'
  calc _ = mapAutFiberSection p a hs hf hy γ' σ := by
        rw [mapAutFiberSection_eq_conj_conj p a hs hf hy γ γ', Splitting.smul_apply,
          arithmeticExtension_rightHom_apply, coe_rationalPointPathSplitting]
    _ = _ := by rw [h, coe_rationalPointSplitting, rationalPointSection_def]

end RationalPointPathSplitting

section IsIso

variable {p hx hy}

/-- **`Sect(Spec k/k)` has exactly one element**: if the structure morphism `p` is an isomorphism,
every class of Galois sections is the class of the rational point `inv p`. -/
theorem SectionClasses.eq_sectionClass_of_isIso [IsIso p] (c : SectionClasses p hx hy) :
    c = sectionClass p hx hy (inv p) (IsIso.inv_hom_id p) := by
  have h (s t : (arithmeticExtension p hx hy).Splitting) : s = t :=
    DFunLike.ext _ _ fun σ ↦ (mapAutFiber_bijective_of_mono p hy).1 <| by
      simpa only [arithmeticExtension_rightHom_apply] using
        (s.rightHom_splitting σ).trans (t.rightHom_splitting σ).symm
  obtain ⟨γ⟩ := nonempty_fiber_iso (Limits.pullbackSection p (Spec.algebraMap k K)
    (Spec.algebraMap k K ≫ inv p)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])) x
  rw [sectionClass_eq_mk p hx hy _ _ γ]
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    congr 1
    exact h _ _

/-- If the structure morphism `p` is an isomorphism, `Sect(X/k)` has exactly one element, the class
of the rational point `inv p`. -/
noncomputable instance SectionClasses.instUniqueOfIsIso [IsIso p] :
    Unique (SectionClasses p hx hy) where
  default := sectionClass p hx hy (inv p) (IsIso.inv_hom_id p)
  uniq := SectionClasses.eq_sectionClass_of_isIso

end IsIso

/-- Two rational points have the same class in `Sect(X/k)` exactly when their Galois sections,
for any choice of étale paths, are conjugate by an element of the geometric fundamental group. -/
theorem sectionClass_eq_sectionClass_iff (b : Spec (.of k) ⟶ X) (hb : b ≫ p = 𝟙 _)
    (γ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x)
    (δ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ b)
      (by rw [Category.assoc, hb, Category.comp_id])) ≅ fiber x) :
    sectionClass p hx hy a ha = sectionClass p hx hy b hb ↔
      ∃ n : Aut (fiber x), ∀ σ : Aut (fiber y),
      rationalPointSection p _ a ha hx hy γ σ =
        mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx n *
          rationalPointSection p _ b hb hx hy δ σ *
            (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx n)⁻¹ := by
  rw [sectionClass_eq_mk p hx hy a ha γ, sectionClass_eq_mk p hx hy b hb δ,
    ContinuousConjClasses.mk_eq_mk_iff]
  refine exists_congr fun n ↦ ?_
  rw [funext_iff]
  simp

section EquivH1

variable [MulDistribMulAction (Aut (fiber y)) (Aut (fiber x))]

section Reference

variable (s₀ : (arithmeticExtension p hx hy).Splitting) (hs₀ : Continuous s₀)
  (hact : ∀ σ n, σ • n = (arithmeticExtension p hx hy).conjAct (s₀ σ) n)

/-- **Galois sections and nonabelian `H¹`.** Let `s₀` be a reference Galois section, and let
`π₁(Spec k, x)` act on `π₁(X_K, x)` by conjugation through `s₀`. Then the class of a Galois
section `s` goes to the class in continuous nonabelian `H¹(π₁(Spec k, x), π₁(X_K, x))` of the
difference cocycle `σ ↦ s σ * (s₀ σ)⁻¹`, and this is a bijection. -/
noncomputable def sectionClassesEquivH1 :
    SectionClasses p hx hy ≃ NonabelianH1 (Aut (fiber y)) (Aut (fiber x)) :=
  s₀.continuousNonabelianH1Equiv hact (isInducing_arithmeticExtension_inl p hx hy) hs₀

/-- Under `TauCeti.FiniteEtaleScheme.sectionClassesEquivH1`, the class of a continuous section
`t` is the class of its difference cocycle with the reference section. -/
@[simp]
theorem sectionClassesEquivH1_mk (t : (arithmeticExtension p hx hy).Splitting)
    (ht : Continuous t) :
    sectionClassesEquivH1 p hx hy s₀ hs₀ hact (ContinuousConjClasses.mk t ht) =
      NonabelianH1.mk (s₀.toCocycleOf hact t
        ((Splitting.continuous_sectionDiff_iff (isInducing_arithmeticExtension_inl p hx hy)
          hs₀).2 ht)) :=
  Splitting.continuousNonabelianH1Equiv_mk _ _ _ t ht

/-- Under `TauCeti.FiniteEtaleScheme.sectionClassesEquivH1`, the class of a cocycle `f` comes
from the section `σ ↦ f σ * s₀ σ`. -/
@[simp]
theorem sectionClassesEquivH1_symm_mk (f : NonabelianH1.Cocycle (Aut (fiber y)) (Aut (fiber x))) :
    (sectionClassesEquivH1 p hx hy s₀ hs₀ hact).symm (NonabelianH1.mk f) =
      ContinuousConjClasses.mk (s₀.ofCocycle hact f)
        (s₀.continuous_ofCocycle hact (isInducing_arithmeticExtension_inl p hx hy).continuous
          hs₀ f) :=
  Splitting.continuousNonabelianH1Equiv_symm_mk _ _ _ f

/-- Under `TauCeti.FiniteEtaleScheme.sectionClassesEquivH1`, the class of the reference section
is the base point. -/
theorem sectionClassesEquivH1_mk_self :
    sectionClassesEquivH1 p hx hy s₀ hs₀ hact (ContinuousConjClasses.mk s₀ hs₀) = 1 :=
  Splitting.continuousNonabelianH1Equiv_mk_self _ _ _

end Reference

variable (b : Spec (.of k) ⟶ X) (hb : b ≫ p = 𝟙 _)
  (δ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ b)
      (by rw [Category.assoc, hb, Category.comp_id])) ≅ fiber x)
  (hact : ∀ σ n, σ • n = (arithmeticExtension p hx hy).conjAct
    (rationalPointSplitting p hx hy b hb δ σ) n)

/-- Take the Galois section `s_b` of a reference rational point `b` as reference section. Under
`TauCeti.FiniteEtaleScheme.sectionClassesEquivH1`, the class `κ_X(a)` of a rational point `a` is
then the class of the difference cocycle `σ ↦ s_a σ * (s_b σ)⁻¹`. -/
theorem sectionClassesEquivH1_sectionClass
    (γ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    sectionClassesEquivH1 p hx hy (rationalPointSplitting p hx hy b hb δ)
        (continuous_rationalPointSplitting p hx hy b hb δ) hact (sectionClass p hx hy a ha) =
      NonabelianH1.mk ((rationalPointSplitting p hx hy b hb δ).toCocycleOf hact
        (rationalPointSplitting p hx hy a ha γ)
        ((Splitting.continuous_sectionDiff_iff
          (isInducing_arithmeticExtension_inl p hx hy)
          (continuous_rationalPointSplitting p hx hy b hb δ)).2
          (continuous_rationalPointSplitting p hx hy a ha γ))) := by
  rw [sectionClass_eq_mk p hx hy a ha γ, sectionClassesEquivH1_mk]

/-- Under `TauCeti.FiniteEtaleScheme.sectionClassesEquivH1` with the Galois section of a reference
rational point as reference section, the class of the reference point is the base point. -/
@[simp]
theorem sectionClassesEquivH1_sectionClass_self :
    sectionClassesEquivH1 p hx hy (rationalPointSplitting p hx hy b hb δ)
      (continuous_rationalPointSplitting p hx hy b hb δ) hact (sectionClass p hx hy b hb) = 1 := by
  rw [sectionClass_eq_mk p hx hy b hb δ, sectionClassesEquivH1_mk_self]

/-- A rational point has the class of the reference point exactly when its class in `H¹` is the
base point. -/
theorem sectionClassesEquivH1_sectionClass_eq_one_iff :
    sectionClassesEquivH1 p hx hy (rationalPointSplitting p hx hy b hb δ)
        (continuous_rationalPointSplitting p hx hy b hb δ) hact (sectionClass p hx hy a ha) = 1 ↔
      sectionClass p hx hy a ha = sectionClass p hx hy b hb := by
  rw [← sectionClassesEquivH1_sectionClass_self p hx hy b hb δ hact, Equiv.apply_eq_iff_eq]

end EquivH1

end TauCeti.FiniteEtaleScheme
