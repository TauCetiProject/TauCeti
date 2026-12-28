/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer

/-!
# Based holonomy of a principal connection

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`) and let `γ : ℝ → B` be a `C²` path which returns at
time `t` to its point at time `s`, `γ t = γ s`. Parallel transport along `γ` from `s` to `t`
(`TauCeti.PrincipalBundle.horizontalLift`) maps the fibre over `γ s` to itself and commutes with
the right action, so for each point `p` over `γ s` it is right multiplication by a unique element
of `G`:

`τ(p) = p · hol_p(γ)`.

This element is the **based holonomy** `TauCeti.PrincipalBundle.holonomy A γ s t p`
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_smul`). Equivariance of
transport makes it change by conjugation under change of the point of the fibre,

`hol_(p g)(γ) = g⁻¹ hol_p(γ) g`

(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_op_smul`). For a path passing three times
through the same point of the base, the holonomies over consecutive time intervals multiply in
the order `hol_[s,u] = hol_[t,u] hol_[s,t]`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`), the holonomy of the later interval
written on the left. This order is chosen so that the law for the concatenation of loops
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_curveConcat`) matches Mathlib's convention
`p * q = q.trans p` for paths. Running backwards gives
the inverse (`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_symm`), and holonomy is invariant
under reparametrization (`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_comp`). Along a
periodic path, the lift after one period is the right translate of the lift by the holonomy
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_add_period`), so moving the base point
along the loop, together with its point of the fibre, does not change the holonomy
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_add_period_horizontalLift`). Loops staying
in an open set over which there is a horizontal local section have trivial holonomy
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`).

**Naturality.** A smooth map `f` from the total space of `P` to that of a principal `H`-bundle,
covering a map `h` of the bases and carrying the horizontal vectors of `A` to horizontal vectors
of `A'`, carries the horizontal lifts of `A` to those of `A'` along `h ∘ γ`
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_mfderiv_mem`); if `f` is
equivariant along `φ : G →* H`, then `hol^(A')_(f p)(h ∘ γ) = φ (hol^A_p(γ))`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_apply_of_mfderiv_mem`). In particular a
smooth equivariant map `f` between the total spaces of principal `G`-bundles carries the
horizontal lifts of `f^* A` to those of `A` along `h ∘ γ`
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_mpullback`), so
`hol^(f^* A)_p(γ) = hol^A_(f p)(h ∘ γ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback`). For a gauge transformation
`Φ_u(x) = x · u(x)` this gives `hol^(Φ_u^* A)_p = u(p)⁻¹ hol^A_p u(p)`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback_gaugeMap`); hence a gauge function
in the stabilizer of `A` takes at every point `p` a value commuting with every holonomy based at
`p` (`TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`).

## Main definitions

* `TauCeti.PrincipalBundle.holonomy A γ s t p`: the holonomy of `A` along `γ` from time `s` to
  time `t`, based at `p`.
* `TauCeti.PrincipalBundle.holonomySet A x₀`: the set of holonomies of `A` along `C²` loops,
  based at `x₀`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_smul`,
  `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_eq_iff`,
  `TauCeti.PrincipalBundle.holonomy_eq_of_horizontalLift_eq`: the defining property
  `τ(p) = p · hol_p(γ)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul`:
  transports along two paths with the same endpoints differ by the holonomy of the loop out along
  one path and back along the other.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_op_smul`: `hol_(p g) = g⁻¹ hol_p g`.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`,
  `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_symm`: composition and inversion.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_curveConcat`,
  `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_comp_one_sub`: the holonomy of a
  concatenation of loops and of a reversed loop.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`: loops over a horizontal local
  section have trivial holonomy.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_apply_of_mfderiv_mem`: holonomy along a
  map of principal bundles which preserves horizontality.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_mem_horizontalDistribution_of_mem_mpullback`:
  a map `f` of total spaces carries horizontal vectors of `f^* A'` to horizontal vectors of `A'`.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback`,
  `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback_gaugeMap`: naturality and gauge
  covariance.
* `TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`: the gauge
  stabilizer of a connection takes values in the centralizer of its holonomy.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §4 (the holonomy group, and its conjugation `Φ(u a) = a⁻¹ Φ(u) a` under change of
  the reference point).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.7 (1) (holonomy groups of principal connections and their conjugation).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

open Classical in
/-- The **based holonomy** of `A` along a path `γ : ℝ → B` from time `s` to time `t`, based at a
point `p` of the total space: the element `g` of `G` with `τ(p) = p · g`, where `τ(p)` is the
parallel transport `TauCeti.PrincipalBundle.horizontalLift A γ s p t` of `p` along `γ` from `s`
to `t`. Whenever the transport of `p` is `p · g` for some `g`, the value is that `g`, which is
unique because the action is free (`TauCeti.PrincipalBundle.holonomy_eq_of_horizontalLift_eq`).
Such a `g` exists when `A` is a connection form, `γ` is `C²`, `p` lies over `γ s` and
`γ t = γ s` (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_smul`); when
no such `g` exists, the value is the junk value `1`. -/
def holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (γ : ℝ → B) (s t : ℝ)
    (p : ManifoldTotalSpace G P) : G :=
  if h : ∃ g : G, horizontalLift A γ s p t = op g • p then h.choose else 1

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] in
/-- If parallel transport of `p` along `γ` from `s` to `t` is `p · g`, then the holonomy is `g`.
This holds with no hypothesis on `A` or `γ`, since the right action is free. -/
theorem holonomy_eq_of_horizontalLift_eq {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {γ : ℝ → B} {s t : ℝ} {p : ManifoldTotalSpace G P} {g : G}
    (h : horizontalLift A γ s p t = op g • p) : holonomy A γ s t p = g := by
  have he : ∃ g : G, horizontalLift A γ s p t = op g • p := ⟨g, h⟩
  rw [holonomy, dite_eq_left he, ← op_smul_eq_op_smul_iff (x := p), ← he.choose_spec, h]

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The set of **based holonomies** of `A` at a point `x₀` of the total space: the holonomies
`hol_(x₀)(γ)` (`TauCeti.PrincipalBundle.holonomy`) of `A` along the `C²` loops `γ` of the base at
the base point of `x₀`, from any time `s` to any time `t` with `γ t = γ s`. For a connection form
it is a subgroup of `G`, the holonomy group `TauCeti.PrincipalBundle.holonomyGroup A x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.coe_holonomyGroup`). -/
def holonomySet (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) : Set G :=
  {h | ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ γ s = proj G P x₀ ∧
      γ t = γ s ∧ holonomy A γ s t x₀ = h}

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- An element of `G` is a based holonomy of `A` at `x₀` when it is the holonomy based at `x₀` of
a `C²` loop at the base point of `x₀`. -/
@[simp]
theorem mem_holonomySet {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x₀ : ManifoldTotalSpace G P} {h : G} :
    h ∈ holonomySet A x₀ ↔ ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧
      γ s = proj G P x₀ ∧ γ t = γ s ∧ holonomy A γ s t x₀ = h :=
  Iff.rfl

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B} {s t u : ℝ}
  {p : ManifoldTotalSpace G P}

/-- **Parallel transport around a loop is right multiplication by the holonomy**: for a `C²` path
`γ` with `γ t = γ s` and a point `p` over `γ s`, transporting `p` along `γ` from `s` to `t` gives
`p · hol_p(γ)`. -/
theorem horizontalLift_eq_op_holonomy_smul (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (hts : γ t = γ s) :
    horizontalLift A γ s p t = op (holonomy A γ s t p) • p := by
  have h : ∃ g : G, horizontalLift A γ s p t = op g • p := by
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq
      ((hp.trans hts.symm).trans (hA.proj_horizontalLift hγ hp t).symm)
    exact ⟨g, hg.symm⟩
  rw [holonomy, dite_eq_left h]
  exact h.choose_spec

/-- **Transports along two paths differ by the holonomy of the loop out along one and back along
the other.** Let `γ` and `γ'` be `C²` paths from the base point of `x₀` to a point `b`, resting at
`b` after time `1`. The transport of `x₀` along `γ` is the right translate of its transport along
`γ'` by the holonomy based at `x₀` around the loop `curveConcat γ (t ↦ γ' (1 - t))`, which runs
out along `γ` and back along `γ'`. -/
theorem horizontalLift_eq_op_holonomy_curveConcat_smul (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {γ' : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ') {b : B} (h₀ : γ 0 = proj G P x₀)
    (h₁ : ∀ t, 1 ≤ t → γ t = b) (h'₀ : γ' 0 = proj G P x₀) (h'₁ : ∀ t, 1 ≤ t → γ' t = b) :
    horizontalLift A γ 0 x₀ 1 =
      op (holonomy A (curveConcat γ fun t ↦ γ' (1 - t)) 0 1 x₀) • horizontalLift A γ' 0 x₀ 1 := by
  set rev : ℝ → B := fun t ↦ γ' (1 - t)
  have hrev : ContMDiff 𝓘(ℝ, ℝ) IB 2 rev :=
    hγ'.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 2 fun t : ℝ ↦ 1 - t))
  have hrev₀ : ∀ t ≤ 0, rev t = b := fun t ht ↦ h'₁ _ (by linarith)
  set δ := curveConcat γ rev with hδdef
  have hδ0 : δ 0 = proj G P x₀ := by rw [hδdef, curveConcat_zero, h₀]
  have hδ1 : δ 1 = δ 0 := by
    rw [hδ0, hδdef, curveConcat_one]
    exact (congrArg γ' (sub_self 1)).trans h'₀
  have hδ : ContMDiff 𝓘(ℝ, ℝ) IB 2 δ := hγ.curveConcat_reverse hγ' h₁ h'₁
  set z := horizontalLift A γ 0 x₀ 1 with hzdef
  set z' := horizontalLift A γ' 0 x₀ 1 with hz'def
  have hz : proj G P z = γ' 1 := by
    rw [hA.proj_horizontalLift hγ h₀.symm, h₁ 1 le_rfl, h'₁ 1 le_rfl]
  have hz' : proj G P z' = γ' 1 := hA.proj_horizontalLift hγ' h'₀.symm 1
  obtain ⟨m, hm⟩ := exists_op_smul_eq_of_proj_eq (hz'.trans hz.symm)
  -- Transport around `δ` is `x₀ ↦ x₀ · hol`: transport `x₀` out along `γ` to `z = z' · m`, then
  -- back along `γ'`, which takes `z'` to `x₀` and hence `z' · m` to `x₀ · m`.
  have h1 : horizontalLift A δ 0 x₀ 1 = op (holonomy A δ 0 1 x₀) • x₀ :=
    hA.horizontalLift_eq_op_holonomy_smul hδ hδ0.symm hδ1
  have h2 : horizontalLift A δ 0 x₀ 1 = horizontalLift A γ' 1 z 0 := by
    rw [hA.horizontalLift_curveConcat hγ hrev h₁ hrev₀ h₀.symm, ← hzdef]
    have hc := hA.horizontalLift_comp hγ' (φ := fun t ↦ 1 - t) (by fun_prop) (s := 0)
      (by rw [sub_zero]; exact hz)
    have h := congrFun hc 1
    simp only [comp_apply, sub_zero, sub_self] at h
    exact h
  have h3 : horizontalLift A γ' 1 z 0 = op m • x₀ := by
    rw [← hm, hA.horizontalLift_op_smul hγ' hz', hz'def,
      hA.horizontalLift_horizontalLift hγ' h'₀.symm 1]
    dsimp only
    rw [hA.horizontalLift_self hγ' h'₀.symm]
  rw [← hm, op_smul_eq_op_smul_iff.1 (h1.symm.trans (h2.trans h3))]

/-- **Characterization of the holonomy**: for a `C²` path `γ` with `γ t = γ s` and a point `p` over
`γ s`, the holonomy is the unique `g` such that transport along `γ` from `s` to `t` takes `p` to
`p · g`. -/
theorem holonomy_eq_iff (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) {g : G} :
    holonomy A γ s t p = g ↔ horizontalLift A γ s p t = op g • p := by
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, op_smul_eq_op_smul_iff]

/-- **Change of the point of the fibre**: the holonomy based at `p · g` is the conjugate
`g⁻¹ hol_p g` of the holonomy based at `p`. -/
theorem holonomy_op_smul (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) (g : G) :
    holonomy A γ s t (op g • p) = g⁻¹ * holonomy A γ s t p * g := by
  rw [hA.holonomy_eq_iff hγ ((ManifoldTotalSpace.proj_smul _ p).trans hp) hts,
    hA.horizontalLift_op_smul hγ hp]
  beta_reduce
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, smul_smul, smul_smul, ← op_mul, ← op_mul,
    mul_assoc, mul_inv_cancel_left]

/-- The holonomy from a time to itself is trivial. -/
theorem holonomy_self (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) : holonomy A γ s s p = 1 := by
  rw [hA.holonomy_eq_iff hγ hp rfl, hA.horizontalLift_self hγ hp, op_one, one_smul]

/-- **Composition of holonomies.** For a `C²` path through the same point of the base at times
`s`, `t` and `u`, the holonomy from `s` to `u` is the holonomy from `s` to `t` followed by that from
`t` to `u`, multiplied in the order `hol_[s,u] = hol_[t,u] hol_[s,t]`. -/
theorem holonomy_trans (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) (hus : γ u = γ s) :
    holonomy A γ s u p = holonomy A γ t u p * holonomy A γ s t p := by
  have hpt : proj G P p = γ t := hp.trans hts.symm
  rw [hA.holonomy_eq_iff hγ hp hus, ← hA.horizontalLift_horizontalLift hγ hp t,
    hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, hA.horizontalLift_op_smul hγ hpt]
  beta_reduce
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ hpt (hus.trans hts.symm), smul_smul, ← op_mul]

/-- **Reversal.** The holonomy from `t` back to `s` is the inverse of the holonomy from `s` to
`t`. -/
theorem holonomy_symm (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy A γ t s p = (holonomy A γ s t p)⁻¹ := by
  have h := hA.holonomy_trans hγ hp hts rfl
  rw [hA.holonomy_self hγ hp] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- **Reparametrization.** For a `C²` change of time `φ : ℝ → ℝ`, the holonomy of `γ ∘ φ` from `s`
to `t` is the holonomy of `γ` from `φ s` to `φ t`. -/
theorem holonomy_comp (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hp : proj G P p = γ (φ s)) :
    holonomy A (γ ∘ φ) s t p = holonomy A γ (φ s) (φ t) p := by
  rw [holonomy, holonomy, hA.horizontalLift_comp hγ hφ hp, comp_apply]

/-- **Holonomy of a reversed loop.** Running a `C²` loop over `[0, 1]` backwards inverts its
holonomy. -/
theorem holonomy_comp_one_sub (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (h₀ : γ 0 = proj G P p) (h₁ : γ 1 = proj G P p) :
    holonomy A (γ ∘ fun t ↦ 1 - t) 0 1 p = (holonomy A γ 0 1 p)⁻¹ := by
  rw [hA.holonomy_comp hγ (by fun_prop) (by simpa using h₁.symm), sub_zero, sub_self,
    hA.holonomy_symm hγ h₀.symm (h₁.trans h₀.symm)]

/-- **Holonomy of a concatenation of loops.** Let `γ₁` and `γ₂` be `C²` loops at the base point of
`p`, the first resting there from time `1` on and the second up to time `0`. The holonomy of their
concatenation `TauCeti.curveConcat γ₁ γ₂` from time `0` to time `1`, based at `p`, is the product
`hol_p(γ₂) hol_p(γ₁)`, in the order of Mathlib's convention `p * q = q.trans p` for loops. -/
theorem holonomy_curveConcat (hA : IsConnectionForm A) {γ₁ γ₂ : ℝ → B}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₂)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = proj G P p) (h₂ : ∀ t ≤ 0, γ₂ t = proj G P p)
    (h₁₀ : γ₁ 0 = proj G P p) (h₂₁ : γ₂ 1 = proj G P p) :
    holonomy A (curveConcat γ₁ γ₂) 0 1 p = holonomy A γ₂ 0 1 p * holonomy A γ₁ 0 1 p := by
  rw [hA.holonomy_eq_iff (hγ₁.curveConcat hγ₂ h₁ h₂) (by rw [curveConcat_zero, h₁₀])
      (by rw [curveConcat_one, curveConcat_zero, h₁₀, h₂₁]),
    hA.horizontalLift_curveConcat hγ₁ hγ₂ h₁ h₂ h₁₀.symm,
    hA.horizontalLift_eq_op_holonomy_smul hγ₁ h₁₀.symm ((h₁ 1 le_rfl).trans h₁₀.symm),
    hA.horizontalLift_op_smul hγ₂ (h₂ 0 le_rfl).symm]
  beta_reduce
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ₂ (h₂ 0 le_rfl).symm (h₂₁.trans (h₂ 0 le_rfl).symm),
    smul_smul, ← op_mul]

/-- The holonomy along a constant path is trivial. -/
theorem holonomy_const (hA : IsConnectionForm A) {b : B} (hp : proj G P p = b) :
    holonomy A (fun _ ↦ b) s t p = 1 := by
  rw [hA.holonomy_eq_iff contMDiff_const hp rfl, hA.horizontalLift_const hp, op_one, one_smul]

/-- **Lifts of periodic paths.** If `γ` is periodic with period `c`, the horizontal lift of `γ`
through `p` at time `s` is, one period later, the right translate of itself by the holonomy of
`γ` from `s` to `s + c`. -/
theorem horizontalLift_add_period (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    {c : ℝ} (hc : Periodic γ c) (hp : proj G P p = γ s) (t : ℝ) :
    horizontalLift A γ s p (t + c) = op (holonomy A γ s (s + c) p) • horizontalLift A γ s p t := by
  have hpc : proj G P p = γ (s + c) := hp.trans (hc s).symm
  have hφ : ContDiff ℝ 2 fun t : ℝ ↦ t + c := contDiff_id.add contDiff_const
  -- Transport from `s + c` to `t + c` along `γ` is transport from `s` to `t` along `γ ∘ (· + c)`,
  -- which is `γ` itself.
  have hshift : horizontalLift A γ (s + c) p (t + c) = horizontalLift A γ s p t := by
    have h := congrFun (hA.horizontalLift_comp hγ hφ hpc) t
    rw [comp_apply, show γ ∘ (fun t : ℝ ↦ t + c) = γ from funext hc] at h
    exact h.symm
  calc horizontalLift A γ s p (t + c)
      = horizontalLift A γ (s + c) (horizontalLift A γ s p (s + c)) (t + c) := by
        rw [hA.horizontalLift_horizontalLift hγ hp]
    _ = op (holonomy A γ s (s + c) p) • horizontalLift A γ s p t := by
        rw [hA.horizontalLift_eq_op_holonomy_smul hγ hp (hc s), hA.horizontalLift_op_smul hγ hpc]
        beta_reduce
        rw [hshift]

/-- **Moving the base point along a periodic path.** If `γ` is periodic with period `c`, the
holonomy of `γ` over the period starting at time `t`, based at the parallel transport of `p` to
time `t`, is the holonomy over the period starting at time `s`, based at `p`. -/
theorem holonomy_add_period_horizontalLift (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {c : ℝ} (hc : Periodic γ c) (hp : proj G P p = γ s) (t : ℝ) :
    holonomy A γ t (t + c) (horizontalLift A γ s p t) = holonomy A γ s (s + c) p := by
  rw [hA.holonomy_eq_iff hγ (hA.proj_horizontalLift hγ hp t) (hc t),
    hA.horizontalLift_horizontalLift hγ hp t, hA.horizontalLift_add_period hγ hc hp t]

/-! ### Naturality and gauge covariance -/

section Naturality

variable {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']

section Hom

variable {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [CompleteSpace EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [T2Space H] [BoundarylessManifold IH H]
  [LieGroup IH ∞ H]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB' IH]
  {A' : SmoothForm (IB'.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace H Q} {h : B → B'}

/-- **Parallel transport along a horizontal map.** Let `f` be a smooth map from the total space of
`P` to that of a principal `H`-bundle `Q`, covering a map `h` of the bases, which carries the
horizontal vectors of a connection form `A` on `P` to horizontal vectors of a connection form `A'`
on `Q`. Then `f` carries the horizontal lift of `γ` for `A` through `p` to the horizontal lift of
`h ∘ γ` for `A'` through `f p`. -/
theorem apply_horizontalLift_of_mfderiv_mem (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hf : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ f)
    (hfh : ∀ x, proj H Q (f x) = h (proj G P x))
    (hfA : ∀ x, ∀ v ∈ horizontalDistribution A x,
      mfderiv (IB.prod IG) (IB'.prod IH) f x v ∈ horizontalDistribution A' (f x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (t : ℝ) :
    f (horizontalLift A γ s p t) = horizontalLift A' (h ∘ γ) s (f p) t := by
  -- The base map is smooth, since its composite with the projection is `proj ∘ f`.
  have hh : ContMDiff IB IB' 2 h :=
    (ManifoldTotalSpace.contMDiff_comp_proj_iff (F := G) (E := P) (IF := IG)).1
      (((ManifoldTotalSpace.contMDiff_proj 2 H Q IB' IH).comp (hf.of_le (by simp))).congr
        fun x ↦ (hfh x).symm)
  have hd := hA.mdifferentiable_horizontalLift hγ hp
  have hfd : MDifferentiable (IB.prod IG) (IB'.prod IH) f := hf.mdifferentiable (by simp)
  have hhor : IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A') (f ∘ horizontalLift A γ s p) :=
    (hA.isHorizontalMap_horizontalLift hγ hp).comp_left (fun _ ↦ hfd _) hd fun _ ↦ hfA _
  have h' := hA'.eq_horizontalLift (hh.comp hγ) (hfd.comp hd) hhor
    (fun t ↦ by rw [comp_apply, hfh, hA.proj_horizontalLift hγ hp, comp_apply]) s
  rw [comp_apply, hA.horizontalLift_self hγ hp] at h'
  exact congrFun h' t

/-- **Holonomy along a horizontal map.** Let `f` be as in
`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_mfderiv_mem`, and equivariant
along a homomorphism `φ : G →* H`. Then the holonomy of `A'` along `h ∘ γ` based at `f p` is the
image under `φ` of the holonomy of `A` along `γ` based at `p`. -/
theorem holonomy_apply_of_mfderiv_mem (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ f) {φ : G →* H}
    (hfφ : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op (φ g) • f x)
    (hfh : ∀ x, proj H Q (f x) = h (proj G P x))
    (hfA : ∀ x, ∀ v ∈ horizontalDistribution A x,
      mfderiv (IB.prod IG) (IB'.prod IH) f x v ∈ horizontalDistribution A' (f x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy A' (h ∘ γ) s t (f p) = φ (holonomy A γ s t p) := by
  refine holonomy_eq_of_horizontalLift_eq ?_
  rw [← hA.apply_horizontalLift_of_mfderiv_mem hA' hf hfh hfA hγ hp,
    hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, hfφ]

end Hom

variable {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle ∞ G Q IB' IG]
  {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q} {h : B → B'}

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] in
/-- A smooth map `f` of total spaces carries the horizontal vectors of the pulled back form
`f^* A'` to horizontal vectors of `A'`. -/
theorem mfderiv_mem_horizontalDistribution_of_mem_mpullback
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x)
    (hv : v ∈ horizontalDistribution (SmoothForm.mpullback f hf A') x) :
    mfderiv (IB.prod IG) (IB'.prod IG) f x v ∈ horizontalDistribution A' (f x) := by
  rwa [mem_horizontalDistribution, SmoothForm.mpullback_apply_one, ← mem_horizontalDistribution]
    at hv

/-- **Naturality of parallel transport.** Let `f` be a smooth equivariant map from the total space
of `P` to that of a principal `G`-bundle `Q`, covering a map `h` of the bases, and let `A'` be a
connection form on `Q`. Then `f` carries the horizontal lift of `γ` for the pulled back connection
`f^* A'` through `p` to the horizontal lift of `h ∘ γ` for `A'` through `f p`. -/
theorem apply_horizontalLift_mpullback (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x)
    (hfh : ∀ x, proj G Q (f x) = h (proj G P x)) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (t : ℝ) :
    f (horizontalLift (SmoothForm.mpullback f hf A') γ s p t) =
      horizontalLift A' (h ∘ γ) s (f p) t :=
  (hA'.mpullback hf hfg).apply_horizontalLift_of_mfderiv_mem hA' hf hfh
    (mfderiv_mem_horizontalDistribution_of_mem_mpullback hf) hγ hp t

/-- **Naturality of holonomy.** For a smooth equivariant map `f` of total spaces covering a map `h`
of the bases and a connection form `A'` on the target, the holonomy of the pulled back connection
`f^* A'` along `γ` based at `p` is the holonomy of `A'` along `h ∘ γ` based at `f p`. -/
theorem holonomy_mpullback (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x)
    (hfh : ∀ x, proj G Q (f x) = h (proj G P x)) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy (SmoothForm.mpullback f hf A') γ s t p = holonomy A' (h ∘ γ) s t (f p) := by
  rw [(hA'.mpullback hf hfg).holonomy_apply_of_mfderiv_mem hA' hf (φ := MonoidHom.id G)
    (fun g x ↦ by rw [MonoidHom.id_apply, hfg]) hfh
    (mfderiv_mem_horizontalDistribution_of_mem_mpullback hf) hγ hp hts, MonoidHom.id_apply]

end Naturality

/-- **Gauge covariance of holonomy.** For a gauge function `u`, the holonomy of the gauge
transformed connection `Φ_u^* A`, with `Φ_u(x) = x · u(x)`, based at `p`, is the conjugate
`u(p)⁻¹ hol_p u(p)` of the holonomy of `A` based at `p`. -/
theorem holonomy_mpullback_gaugeMap (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G}
    (hu : u ∈ gaugeGroup G P IB IG) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s)
    (hts : γ t = γ s) :
    holonomy (SmoothForm.mpullback (gaugeMap u)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) A) γ s t p =
      (u p)⁻¹ * holonomy A γ s t p * u p := by
  rw [hA.holonomy_mpullback _ (gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup hu))
      (h := id) (proj_gaugeMap u) hγ hp hts, id_comp, gaugeMap_apply,
    hA.holonomy_op_smul hγ hp hts]

/-- **The stabilizer of a connection centralizes its holonomy.** A gauge function fixing the
connection form `A` takes at every point `p` a value commuting with every holonomy of `A` based
at `p`. -/
theorem commute_holonomy_of_mem_gaugeStabilizer (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    Commute ((u : ManifoldTotalSpace G P → G) p) (holonomy A γ s t p) := by
  have h := hA.holonomy_mpullback_gaugeMap u.property hγ hp hts
  rw [mem_gaugeStabilizer_iff.1 hu, mul_assoc, eq_inv_mul_iff_mul_eq] at h
  exact h

end IsConnectionForm

namespace IsHorizontalSectionOn

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B}
  {s : B → ManifoldTotalSpace G P} {U : Set B}

/-- **Loops over a horizontal local section have trivial holonomy.** If a `C²` path `γ` stays in an
open set `U` over which there is a horizontal local section and returns at time `t` to its point at
time `t₀`, its holonomy based at every point over `γ t₀` is trivial. -/
theorem holonomy_eq_one (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A)
    (hU : IsOpen U) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγU : ∀ t, γ t ∈ U) {t₀ t : ℝ}
    (hts : γ t = γ t₀) {p : ManifoldTotalSpace G P} (hp : proj G P p = γ t₀) :
    holonomy A γ t₀ t p = 1 := by
  have hs₀ : proj G P (s (γ t₀)) = γ t₀ := hs.proj_apply _ (hγU t₀)
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq (hs₀.trans hp.symm)
  have h₁ : holonomy A γ t₀ t (s (γ t₀)) = 1 := by
    rw [hA.holonomy_eq_iff hγ hs₀ hts, hs.horizontalLift_eq_comp hA hU hγ hγU, comp_apply, hts,
      op_one, one_smul]
  rw [hA.holonomy_op_smul hγ hs₀ hts, h₁, mul_one, inv_mul_cancel]

end IsHorizontalSectionOn

end PrincipalBundle

end TauCeti
