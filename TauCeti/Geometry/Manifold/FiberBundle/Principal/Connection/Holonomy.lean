/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation

/-!
# Based holonomy of a principal connection

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`) and let `γ : ℝ → B` be a `C¹` path which returns at
time `t` to its point at time `s`, `γ t = γ s`. Parallel transport along `γ` from `s` to `t`
(`TauCeti.PrincipalBundle.horizontalLift`) maps the fibre over `γ s` to itself and commutes with
the right action, so for each point `p` over `γ s` it is right multiplication by a unique element
of `G`:

`τ(p) = p · hol_p(γ)`.

This element is the **based holonomy** `TauCeti.PrincipalBundle.holonomy A γ s t p`
(`TauCeti.PrincipalBundle.horizontalLift_eq_op_holonomy_smul`). Equivariance of
transport makes it change by conjugation under change of the point of the fibre,

`hol_(p g)(γ) = g⁻¹ hol_p(γ) g`

(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_op_smul`). For a path passing three times
through the same point of the base, the holonomies over consecutive time intervals multiply in
the order `hol_[s,u] = hol_[t,u] hol_[s,t]`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`), the holonomy of the later interval
written on the left. This agrees with the law for concatenating loops resting at their junction
whose lifts project to them
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_curveConcat_of_proj`), as the lifts of `C¹`
loops do for a complete group model
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_curveConcat`). Under the same completeness
assumption, for two `C¹` paths with the same endpoints resting at their common destination,
transport along one differs from transport along the other by the holonomy of the loop out and back
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul`).
The order matches Mathlib's convention `p * q = q.trans p` for paths. Running backwards gives
the inverse (`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_symm`). When the group model is
complete, holonomy is invariant under differentiable changes of time
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_comp`). Along a periodic path, the lift
after one period is the right translate of the lift by the holonomy
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_add_period`), so moving the base point
along the loop, together with its point of the fibre, does not change the holonomy
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_add_period_horizontalLift`). Loops staying
in an open set over which there is a horizontal local section have trivial holonomy
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`).

**Naturality.** Suppose the source group model is complete and `p` lies over `γ s` for the `C¹`
loop above. A smooth map `f` from the total space of `P` to that of a principal `H`-bundle,
covering a map `h` of the bases and carrying the horizontal vectors of `A` to horizontal vectors
of `A'`, carries the horizontal lifts of `A` to those of `A'` along `h ∘ γ`
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_mfderiv_mem`); if `f` is
equivariant on the orbit of `p` along `φ : G → H`, then `hol^(A')_(f p)(h ∘ γ) = φ (hol^A_p(γ))`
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
* `TauCeti.PrincipalBundle.holonomySet A x₀`: the set of holonomies of `A` along `C¹` loops,
  based at `x₀`.

## Main results

* `TauCeti.PrincipalBundle.horizontalLift_eq_op_holonomy_smul`,
  `TauCeti.PrincipalBundle.holonomy_eq_iff`,
  `TauCeti.PrincipalBundle.holonomy_eq_of_horizontalLift_eq`: the defining property
  `τ(p) = p · hol_p(γ)`.
* `MDifferentiable.smul_apply_eq_of_mem_holonomySet`: the value at `x₀` of an equivariant map
  whose derivative vanishes on horizontal vectors is fixed by every based holonomy at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul`:
  for a complete group model, transports along two `C¹` paths with the same endpoints, resting at
  their common destination, differ by the holonomy of the loop out and back.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_op_smul`: `hol_(p g) = g⁻¹ hol_p g`.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`,
  `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_symm`: composition and inversion.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_curveConcat_of_proj`: the holonomy of a
  concatenation of loops resting at the junction whose lifts project to them.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_curveConcat`: the holonomy of a concatenation
  of `C¹` loops resting at the junction when the group model is complete.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_comp_one_sub`: reversal inverts holonomy.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`: loops over a horizontal local
  section have trivial holonomy.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_apply_of_mfderiv_mem`: holonomy along a
  map of principal bundles which preserves horizontality.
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
open scoped ContDiff Manifold Pointwise
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

open Classical in
/-- The **based holonomy** of `A` along a path `γ : ℝ → B` from time `s` to time `t`, based at a
point `p` of the total space, is a chosen element `g` of `G` with `τ(p) = p · g`, where `τ(p)` is
the parallel transport `TauCeti.PrincipalBundle.horizontalLift A γ s p t` of `p` along `γ` from
`s` to `t` (`TauCeti.PrincipalBundle.horizontalLift_eq_op_holonomy_smul_of_exists`). If there
is no such `g`, the value is `1` (`TauCeti.PrincipalBundle.holonomy_eq_one_of_not_exists`).
For a free action such a `g` is unique when it exists
(`TauCeti.PrincipalBundle.holonomy_eq_of_horizontalLift_eq`). For a fibrewise transitive action
it exists whenever `γ t = γ s` (`TauCeti.PrincipalBundle.horizontalLift_eq_op_holonomy_smul`).
Both conditions hold for principal bundles. -/
def holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (γ : ℝ → B) (s t : ℝ)
    (p : ManifoldTotalSpace G P) : G :=
  if h : ∃ g : G, horizontalLift A γ s p t = op g • p then h.choose else 1

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {γ : ℝ → B} {s t : ℝ} {p : ManifoldTotalSpace G P}

/-- Horizontal lifts from the same point with equal endpoints give equal holonomy, even when this is
the default value or the right action is not free. -/
theorem holonomy_congr {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {γ' : ℝ → B} {s' t' : ℝ}
    (h : horizontalLift A γ s p t = horizontalLift A' γ' s' p t') :
    holonomy A γ s t p = holonomy A' γ' s' t' p := by
  rw [holonomy, holonomy, h]

/-- If the endpoint of the lift is a right translate of `p`, holonomy chooses a translating
element, even when the right action is not free. -/
theorem horizontalLift_eq_op_holonomy_smul_of_exists
    (h : ∃ g : G, horizontalLift A γ s p t = op g • p) :
    horizontalLift A γ s p t = op (holonomy A γ s t p) • p := by
  rw [holonomy, dite_eq_left h]
  exact h.choose_spec

/-- If the endpoint of the lift is not a right translate of `p`, holonomy defaults to `1`. -/
@[simp]
theorem holonomy_eq_one_of_not_exists
    (h : ¬ ∃ g : G, horizontalLift A γ s p t = op g • p) : holonomy A γ s t p = 1 := by
  rw [holonomy, dite_eq_right h]

/-- The set of **based holonomies** of `A` at a point `x₀` of the total space: the holonomies
`hol_(x₀)(γ)` (`TauCeti.PrincipalBundle.holonomy`) of `A` along the `C¹` loops `γ` of the base at
the base point of `x₀`, from any time `s` to any time `t` with `γ t = γ s`. For a connection form
on a principal bundle this is a subgroup of `G`, the holonomy group
`TauCeti.PrincipalBundle.holonomyGroup A x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.coe_holonomyGroup`). -/
def holonomySet (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) : Set G :=
  {h | ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 1 γ ∧ γ s = proj G P x₀ ∧
      γ t = γ s ∧ holonomy A γ s t x₀ = h}

/-- An element of `G` is a based holonomy of `A` at `x₀` when it is the holonomy based at `x₀` of
a `C¹` loop at the base point of `x₀`. -/
@[simp]
theorem mem_holonomySet {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x₀ : ManifoldTotalSpace G P} {h : G} :
    h ∈ holonomySet A x₀ ↔ ∃ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 1 γ ∧
      γ s = proj G P x₀ ∧ γ t = γ s ∧ holonomy A γ s t x₀ = h :=
  Iff.rfl

section Free

variable [IsCancelSMul Gᵐᵒᵖ (ManifoldTotalSpace G P)]

/-- If parallel transport of `p` along `γ` from `s` to `t` is `p · g`, then the holonomy is `g`.
This holds with no hypothesis on `A` or `γ`, since the right action is free. -/
theorem holonomy_eq_of_horizontalLift_eq {g : G}
    (h : horizontalLift A γ s p t = op g • p) : holonomy A γ s t p = g :=
  op_injective <| IsCancelSMul.right_cancel _ _ p
    ((horizontalLift_eq_op_holonomy_smul_of_exists ⟨g, h⟩).symm.trans h)

/-- For a free action the holonomy from a time to itself is trivial, even for fallback lifts. -/
@[simp]
theorem holonomy_self
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (γ : ℝ → B) (s : ℝ) (p : ManifoldTotalSpace G P) : holonomy A γ s s p = 1 :=
  holonomy_eq_of_horizontalLift_eq (by rw [horizontalLift_self, op_one, one_smul])

/-- For a free action holonomy is trivial if the start lies outside the initial fibre. -/
@[simp]
theorem holonomy_eq_one_of_proj_ne
    (hp : proj G P p ≠ γ s) : holonomy A γ s t p = 1 :=
  holonomy_eq_of_horizontalLift_eq (by rw [horizontalLift_of_proj_ne A γ s p hp, op_one, one_smul])

/-- For a free action holonomy is trivial away from loops. A projecting lift changes fibres,
while the constant fallback always gives the identity. -/
@[simp]
theorem holonomy_eq_one_of_ne
    (hne : γ t ≠ γ s) : holonomy A γ s t p = 1 := by
  rcases proj_horizontalLift_or_eq_const A γ s p with h | h
  · apply holonomy_eq_one_of_not_exists
    rintro ⟨g, hg⟩
    apply hne
    rw [← h t, hg, ManifoldTotalSpace.proj_smul, ← h s, horizontalLift_self]
  · exact holonomy_eq_of_horizontalLift_eq (by rw [h, op_one, one_smul])

end Free

/-- **Transport around a loop is right multiplication by the holonomy.** The identity holds
for fibrewise transitive actions and arbitrary forms and paths, including the constant fallback. -/
theorem horizontalLift_eq_op_holonomy_smul [∀ b, MulAction.IsPretransitive Gᵐᵒᵖ (P b)]
    (hts : γ t = γ s) :
    horizontalLift A γ s p t = op (holonomy A γ s t p) • p := by
  obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
    (proj_horizontalLift_eq_of_eq A γ s p hts).symm
  exact horizontalLift_eq_op_holonomy_smul_of_exists ⟨g, hg.symm⟩

/-- **Characterization of holonomy.** For a free, fibrewise transitive action, if `γ t = γ s`, the
holonomy is the unique `g` such that transport along `γ` from `s` to `t` takes `p` to `p · g`. -/
theorem holonomy_eq_iff [IsCancelSMul Gᵐᵒᵖ (ManifoldTotalSpace G P)]
    [∀ b, MulAction.IsPretransitive Gᵐᵒᵖ (P b)] (hts : γ t = γ s) {g : G} :
    holonomy A γ s t p = g ↔ horizontalLift A γ s p t = op g • p :=
  ⟨fun h ↦ h ▸ horizontalLift_eq_op_holonomy_smul hts, holonomy_eq_of_horizontalLift_eq⟩

/-- **The values of horizontally constant equivariant maps are fixed by the holonomy.** Let `u` be a
differentiable map on the total space whose derivative vanishes on horizontal vectors, with
`u(x₀ · g) = g⁻¹ • u(x₀)` for every `g`. Then `h • u(x₀) = u(x₀)` for every based holonomy `h` of
`A` at `x₀`. This holds for every one-form `A` and every fibrewise transitive right action. -/
theorem _root_.MDifferentiable.smul_apply_eq_of_mem_holonomySet
    {F : Type*} {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F] [MulAction G F]
    [∀ b, MulAction.IsPretransitive Gᵐᵒᵖ (P b)] {x₀ : ManifoldTotalSpace G P}
    {u : ManifoldTotalSpace G P → F} (hu : MDifferentiable (IB.prod IG) IF u)
    (huA : ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IF u x w = 0)
    (hux : ∀ g : G, u (op g • x₀) = g⁻¹ • u x₀) {h : G} (hh : h ∈ holonomySet A x₀) :
    h • u x₀ = u x₀ := by
  obtain ⟨γ, s, t, -, -, hts, rfl⟩ := mem_holonomySet.1 hh
  -- Transport around the loop takes `x₀` to `x₀ · hol`, and `u` does not change along it.
  have hu₀ := apply_horizontalLift_of_mfderiv_apply_eq_zero A γ s x₀ hu huA t
  rw [horizontalLift_eq_op_holonomy_smul hts, hux, inv_smul_eq_iff] at hu₀
  exact hu₀.symm

variable [PrincipalBundle G P] {u : ℝ}

namespace IsConnectionForm

variable [CompleteSpace EG]

/-- **Transports along two paths differ by the holonomy of the loop out along one and back along
the other.** Suppose the group model is complete. Let `γ` and `γ'` be `C¹` paths from `a` to `b`,
resting at `b` after time `1`. Transport of `x₀` along `γ` is the right translate of its transport
along `γ'` by the holonomy of the loop out along `γ` and back along `γ'`. Off the fibre at `a`, both
lifts fix `x₀`. -/
theorem horizontalLift_eq_op_holonomy_curveConcat_smul (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {γ' : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ)
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ') {a b : B} (h₀ : γ 0 = a)
    (h₁ : ∀ t, 1 ≤ t → γ t = b) (h'₀ : γ' 0 = a) (h'₁ : ∀ t, 1 ≤ t → γ' t = b) :
    horizontalLift A γ 0 x₀ 1 =
      op (holonomy A (curveConcat γ fun t ↦ γ' (1 - t)) 0 1 x₀) • horizontalLift A γ' 0 x₀ 1 := by
  set rev : ℝ → B := fun t ↦ γ' (1 - t)
  set δ := curveConcat γ rev with hδdef
  have hδ0 : δ 0 = a := by rw [hδdef, curveConcat_zero, h₀]
  by_cases hx : proj G P x₀ = a
  case neg =>
    have hne {u : B} (hu : u = a) : proj G P x₀ ≠ u := fun h ↦ hx (h.trans hu)
    rw [horizontalLift_of_proj_ne A γ 0 _ (hne h₀), horizontalLift_of_proj_ne A γ' 0 _ (hne h'₀),
      holonomy_eq_one_of_proj_ne (hne hδ0), op_one, one_smul]
  have hrev : ContMDiff 𝓘(ℝ, ℝ) IB 1 rev :=
    hγ'.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ 1 - t))
  have hrev₀ : ∀ t ≤ 0, rev t = b := fun t ht ↦ h'₁ _ (by linarith)
  have hδ1 : δ 1 = δ 0 := by
    rw [hδ0, hδdef, curveConcat_one]
    exact (congrArg γ' (sub_self 1)).trans h'₀
  set z := horizontalLift A γ 0 x₀ 1 with hzdef
  have hz : proj G P z = γ' 1 := by
    rw [hA.proj_horizontalLift hγ (hx.trans h₀.symm), h₁ 1 le_rfl, h'₁ 1 le_rfl]
  -- Returning from `z` along `γ'` completes the loop. Restart this lift at time zero.
  have hback : horizontalLift A γ' 1 z 0 = op (holonomy A δ 0 1 x₀) • x₀ := by
    rw [← horizontalLift_eq_op_holonomy_smul hδ1, hδdef,
      hA.horizontalLift_curveConcat hγ hrev h₁ hrev₀ (hx.trans h₀.symm), ← hzdef]
    simpa only [rev, comp_def, sub_zero, sub_self] using
      (hA.horizontalLift_comp_one_sub (γ := γ') (s := 0) (p₀ := z) 1).symm
  have h := congrFun (hA.horizontalLift_horizontalLift hz 0) 1
  rw [hback, hA.horizontalLift_op_smul, horizontalLift_self] at h
  exact h.symm

omit [CompleteSpace EG] in
/-- **Change of the point of the fibre**: the holonomy based at `p · g` is the conjugate
`g⁻¹ hol_p g` of the holonomy based at `p`. This also holds off loops: if the lift ends in a
different fibre, both holonomies default to `1`. -/
theorem holonomy_op_smul (hA : IsConnectionForm A) (g : G) :
    holonomy A γ s t (op g • p) = g⁻¹ * holonomy A γ s t p * g := by
  by_cases hts : γ t = γ s
  · rw [holonomy_eq_iff hts, hA.horizontalLift_op_smul]
    beta_reduce
    rw [horizontalLift_eq_op_holonomy_smul hts, smul_smul, smul_smul, ← op_mul, ← op_mul,
      mul_assoc, mul_inv_cancel_left]
  · rw [holonomy_eq_one_of_ne hts, holonomy_eq_one_of_ne hts, mul_one, inv_mul_cancel]

omit [CompleteSpace EG] in
/-- Changing the point of the fibre from `x₀` to `x₀ · g` conjugates the set of holonomies
of `C¹` loops by `g⁻¹`, even when the group model is incomplete. -/
theorem holonomySet_op_smul (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) (g : G) :
    holonomySet A (op g • x₀) = MulAut.conj g⁻¹ • holonomySet A x₀ := by
  ext h
  simp only [Set.mem_smul_set_iff_inv_smul_mem, mem_holonomySet,
    ManifoldTotalSpace.proj_smul, hA.holonomy_op_smul, eq_inv_smul_iff]
  simp only [MulAut.smul_def, MulAut.conj_apply, inv_inv]

omit [CompleteSpace EG] in
/-- **Composition of holonomies.** For a path through the same point of the base at times
`s`, `t` and `u`, the holonomy from `s` to `u` is the holonomy from `s` to `t` followed by that from
`t` to `u`, multiplied in the order `hol_[s,u] = hol_[t,u] hol_[s,t]`. -/
theorem holonomy_trans (hA : IsConnectionForm A) (hts : γ t = γ s) (hus : γ u = γ s) :
    holonomy A γ s u p = holonomy A γ t u p * holonomy A γ s t p := by
  have restart : horizontalLift A γ t (horizontalLift A γ s p t) = horizontalLift A γ s p := by
    by_cases hp : proj G P p = γ s
    · exact hA.horizontalLift_horizontalLift hp t
    · rw [horizontalLift_of_proj_ne A γ s p hp,
        horizontalLift_of_proj_ne A γ t p (fun h ↦ hp (h.trans hts))]
  rw [holonomy_eq_iff hus, ← restart,
    horizontalLift_eq_op_holonomy_smul hts, hA.horizontalLift_op_smul]
  beta_reduce
  rw [horizontalLift_eq_op_holonomy_smul (hus.trans hts.symm), smul_smul, ← op_mul]

omit [CompleteSpace EG] in
/-- **Reversal.** The holonomy from `t` back to `s` is the inverse of the holonomy from `s` to
`t`. -/
theorem holonomy_symm (hA : IsConnectionForm A) :
    holonomy A γ t s p = (holonomy A γ s t p)⁻¹ := by
  by_cases hts : γ t = γ s
  case neg => rw [holonomy_eq_one_of_ne (Ne.symm hts), holonomy_eq_one_of_ne hts, inv_one]
  have h := hA.holonomy_trans (p := p) hts rfl
  rw [holonomy_self] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- **Reparametrization.** Suppose the group model is complete, `γ` is `C¹` and the change of
time `φ : ℝ → ℝ` is differentiable. The holonomy of `γ ∘ φ` from `s` to `t` is the holonomy of `γ`
from `φ s` to `φ t`. -/
theorem holonomy_comp (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) :
    holonomy A (γ ∘ φ) s t p = holonomy A γ (φ s) (φ t) p := by
  exact holonomy_congr (congrFun (hA.horizontalLift_comp hγ hφ) t)

omit [CompleteSpace EG] in
/-- Running any path over `[0, 1]` backwards inverts its holonomy. Reversal preserves the
existence of a lift in both directions, so the constant fallback also respects reversal. -/
theorem holonomy_comp_one_sub (hA : IsConnectionForm A) :
    holonomy A (γ ∘ fun t ↦ 1 - t) 0 1 p = (holonomy A γ 0 1 p)⁻¹ := by
  rw [← hA.holonomy_symm]
  apply holonomy_congr
  rw [hA.horizontalLift_comp_one_sub, sub_zero, sub_self]

omit [CompleteSpace EG] in
/-- If the lift of a loop `γ` through `p` at time `s` projects to `γ`, so does the lift through `p`
at any other time `t` at which `γ` passes through the same point. -/
theorem proj_horizontalLift_of_eq (hA : IsConnectionForm A) (hts : γ t = γ s)
    (h : ∀ u, proj G P (horizontalLift A γ s p u) = γ u) (u : ℝ) :
    proj G P (horizontalLift A γ t p u) = γ u := by
  have hp : proj G P p = γ s := by simpa only [horizontalLift_self] using h s
  have hr := congrFun (hA.horizontalLift_horizontalLift hp t) u
  rw [horizontalLift_eq_op_holonomy_smul hts, hA.horizontalLift_op_smul] at hr
  rw [← h u, ← hr, ManifoldTotalSpace.proj_smul]

section Concatenation

variable {γ₁ γ₂ : ℝ → B} {b : B}

omit [CompleteSpace EG] in
/-- The lift of a loop `γ₁` at `b` ends at a right translate of `p`, so a loop at `b` whose lift
through `p` projects to it also has a lift through that end which projects to it. -/
private theorem proj_horizontalLift_horizontalLift_one (hA : IsConnectionForm A)
    (h₁₀ : γ₁ 0 = b) (h₁₁ : γ₁ 1 = b) (hπ₂ : ∀ u, proj G P (horizontalLift A γ₂ 0 p u) = γ₂ u)
    (u : ℝ) : proj G P (horizontalLift A γ₂ 0 (horizontalLift A γ₁ 0 p 1) u) = γ₂ u := by
  rw [horizontalLift_eq_op_holonomy_smul (h₁₁.trans h₁₀.symm), hA.horizontalLift_op_smul,
    ManifoldTotalSpace.proj_smul, hπ₂]

omit [CompleteSpace EG] in
/-- Let `γ₁` and `γ₂` be loops at `b` which rest at their junction, and whose horizontal lifts
through `p` project to them. Then the horizontal lift through `p` of their concatenation projects to
it. -/
theorem proj_horizontalLift_curveConcat_of_proj_of_eq (hA : IsConnectionForm A)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = b) (h₂ : ∀ t ≤ 0, γ₂ t = b) (h₁₀ : γ₁ 0 = b)
    (hπ₁ : ∀ u, proj G P (horizontalLift A γ₁ 0 p u) = γ₁ u)
    (hπ₂ : ∀ u, proj G P (horizontalLift A γ₂ 0 p u) = γ₂ u) (u : ℝ) :
    proj G P (horizontalLift A (curveConcat γ₁ γ₂) 0 p u) = curveConcat γ₁ γ₂ u :=
  hA.proj_horizontalLift_curveConcat_of_proj h₁ h₂ hπ₁
    (hA.proj_horizontalLift_horizontalLift_one h₁₀ (h₁ 1 le_rfl) hπ₂) u

omit [CompleteSpace EG] in
/-- **Holonomy of a concatenation of loops whose lifts exist.** Let `γ₁` and `γ₂` be loops at `b`,
with `γ₁` resting at `b` from time `1` on and `γ₂` resting there up to time `0`, whose horizontal
lifts through `p` project to them. The holonomy of their concatenation `TauCeti.curveConcat γ₁ γ₂`
from time `0` to time `1`, based at `p`, is the product `hol_p(γ₂) hol_p(γ₁)`. -/
theorem holonomy_curveConcat_of_proj (hA : IsConnectionForm A)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = b) (h₂ : ∀ t ≤ 0, γ₂ t = b) (h₁₀ : γ₁ 0 = b) (h₂₁ : γ₂ 1 = b)
    (hπ₁ : ∀ u, proj G P (horizontalLift A γ₁ 0 p u) = γ₁ u)
    (hπ₂ : ∀ u, proj G P (horizontalLift A γ₂ 0 p u) = γ₂ u) :
    holonomy A (curveConcat γ₁ γ₂) 0 1 p = holonomy A γ₂ 0 1 p * holonomy A γ₁ 0 1 p := by
  apply holonomy_eq_of_horizontalLift_eq
  rw [hA.horizontalLift_curveConcat_of_proj h₁ h₂ hπ₁
      (hA.proj_horizontalLift_horizontalLift_one h₁₀ (h₁ 1 le_rfl) hπ₂), curveConcat_one,
    horizontalLift_eq_op_holonomy_smul ((h₁ 1 le_rfl).trans h₁₀.symm), hA.horizontalLift_op_smul]
  beta_reduce
  rw [horizontalLift_eq_op_holonomy_smul (h₂₁.trans (h₂ 0 le_rfl).symm), smul_smul, ← op_mul]

/-- **Holonomy of a concatenation of loops.** Suppose the group model is complete.
Let `γ₁` and `γ₂` be `C¹` loops at `b`, with `γ₁` resting at `b` from time `1` on
and `γ₂` resting there up to time `0`. The holonomy of their
concatenation `TauCeti.curveConcat γ₁ γ₂` from time `0` to time `1`, based at `p`, is the product
`hol_p(γ₂) hol_p(γ₁)`, in the order of Mathlib's convention `p * q = q.trans p` for loops. -/
theorem holonomy_curveConcat (hA : IsConnectionForm A)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ₂)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = b) (h₂ : ∀ t ≤ 0, γ₂ t = b)
    (h₁₀ : γ₁ 0 = b) (h₂₁ : γ₂ 1 = b) :
    holonomy A (curveConcat γ₁ γ₂) 0 1 p = holonomy A γ₂ 0 1 p * holonomy A γ₁ 0 1 p := by
  by_cases hp : proj G P p = b
  · exact hA.holonomy_curveConcat_of_proj h₁ h₂ h₁₀ h₂₁
      (hA.proj_horizontalLift hγ₁ (hp.trans h₁₀.symm))
      (hA.proj_horizontalLift hγ₂ (hp.trans (h₂ 0 le_rfl).symm))
  · have h₀ : curveConcat γ₁ γ₂ 0 = b := curveConcat_zero.trans h₁₀
    have hne {u : B} (hu : u = b) : proj G P p ≠ u := fun h ↦ hp (h.trans hu)
    rw [holonomy_eq_one_of_proj_ne (hne h₀), holonomy_eq_one_of_proj_ne (hne (h₂ 0 le_rfl)),
      holonomy_eq_one_of_proj_ne (hne h₁₀), one_mul]

end Concatenation

omit [CompleteSpace EG] in
/-- The holonomy along a constant path is trivial. -/
@[simp]
theorem holonomy_const (hA : IsConnectionForm A) {b : B} :
    holonomy A (fun _ ↦ b) s t p = 1 :=
  holonomy_eq_of_horizontalLift_eq (by rw [hA.horizontalLift_const, op_one, one_smul])

omit [CompleteSpace EG] in
/-- **Lifts of periodic paths.** If `γ` is periodic with period `c`, the horizontal lift of `γ`
through `p` at time `s` is, one period later, the right translate of itself by the holonomy of
`γ` from `s` to `s + c`. -/
theorem horizontalLift_add_period (hA : IsConnectionForm A) {c : ℝ} (hc : Periodic γ c) (t : ℝ) :
    horizontalLift A γ s p (t + c) = op (holonomy A γ s (s + c) p) • horizontalLift A γ s p t := by
  rcases proj_horizontalLift_or_eq_const A γ s p with h | h
  · have hshift := hA.horizontalLift_comp_of_proj (φ := fun u ↦ u + c) (by fun_prop)
      (fun u ↦ h (u + c)) s
    rw [show γ ∘ (fun u ↦ u + c) = γ from funext hc, horizontalLift_eq_op_holonomy_smul (hc s),
      hA.horizontalLift_op_smul] at hshift
    exact congrFun hshift t
  · have he := horizontalLift_eq_op_holonomy_smul (A := A) (p := p) (hc s)
    rw [h] at he ⊢
    exact he

omit [CompleteSpace EG] in
/-- **Moving the base point along a periodic path.** If `γ` is periodic with period `c`, the
holonomy of `γ` over the period starting at time `t`, based at the parallel transport of `p` to
time `t`, is the holonomy over the period starting at time `s`, based at `p`. -/
theorem holonomy_add_period_horizontalLift (hA : IsConnectionForm A)
    {c : ℝ} (hc : Periodic γ c) (hp : proj G P p = γ s) (t : ℝ) :
    holonomy A γ t (t + c) (horizontalLift A γ s p t) = holonomy A γ s (s + c) p := by
  rw [holonomy_eq_iff (hc t),
    hA.horizontalLift_horizontalLift hp t, hA.horizontalLift_add_period hc t]

/-! ### Naturality and gauge covariance -/

section Naturality

variable {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']

section Hom

variable {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB' IH]
  {A' : SmoothForm (IB'.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace H Q} {h : B → B'}

omit [CompleteSpace EG] [PrincipalBundle G P] [PrincipalBundle H Q] in
/-- With fibrewise transitive source action and free target action, an equivariant map that
matches the transported endpoints of a source loop and a target path intertwines holonomies.
This also applies to constant fallback lifts. -/
theorem _root_.TauCeti.PrincipalBundle.holonomy_apply_of_horizontalLift_eq
    [∀ b, MulAction.IsPretransitive Gᵐᵒᵖ (P b)] [IsCancelSMul Hᵐᵒᵖ (ManifoldTotalSpace H Q)]
    {φ : G → H} {γ' : ℝ → B'} {s' t' : ℝ}
    (hfφ : ∀ g : G, f (op g • p) = op (φ g) • f p)
    (he : f (horizontalLift A γ s p t) = horizontalLift A' γ' s' (f p) t')
    (hts : γ t = γ s) :
    holonomy A' γ' s' t' (f p) = φ (holonomy A γ s t p) := by
  apply holonomy_eq_of_horizontalLift_eq
  rw [← he, horizontalLift_eq_op_holonomy_smul hts, hfφ]

/-- **Holonomy along a horizontal map.** Let `f` be as in
`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_mfderiv_mem`, and equivariant
along a function `φ : G → H` on the orbit of `p`. Suppose the source group model is complete
and `γ` is a `C¹` path with `γ t = γ s` and `p` lies over `γ s`. Then the holonomy of `A'` along
`h ∘ γ` based at `f p` is the image under `φ` of the holonomy of `A` along `γ` based at `p`. -/
theorem holonomy_apply_of_mfderiv_mem (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hf : MDifferentiable (IB.prod IG) (IB'.prod IH) f) {φ : G → H}
    (hfφ : ∀ g : G, f (op g • p) = op (φ g) • f p)
    (hfh : ∀ x, proj H Q (f x) = h (proj G P x))
    (hfA : ∀ x, ∀ v ∈ horizontalDistribution A x,
      mfderiv (IB.prod IG) (IB'.prod IH) f x v ∈ horizontalDistribution A' (f x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ) (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy A' (h ∘ γ) s t (f p) = φ (holonomy A γ s t p) :=
  holonomy_apply_of_horizontalLift_eq (φ := φ) hfφ
    (hA.apply_horizontalLift_of_mfderiv_mem hA' hf hfh hfA hγ hp t) hts

/-- **Holonomy along an equivariant map.** Suppose the source group model is complete and a
smooth fibrewise map `f` satisfies `f^* A' = D ∘ A` for a continuous linear map `D` and connection
forms `A` and `A'`. If `f(p · g) = f(p) · φ(g)` for a function `φ : G → H` and every `g`,
then the holonomy of `A'` along a `C¹` path based at `f(p)` is the image under `φ` of the holonomy
of `A` based at `p`. -/
theorem holonomy_fiberwiseMap
    {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
    [ContMDiffFiberBundle ∞ H Q IB IH]
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
    {f : ∀ b, P b → Q b}
    {hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f)}
    {D : EG →L[ℝ] EH}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff D A)
    {φ : G → H} (hfφ : ∀ g : G, fiberwiseMap f (op g • p) =
      op (φ g) • fiberwiseMap (F := G) (F' := H) f p)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ) :
    holonomy A' γ s t (fiberwiseMap (F := G) (F' := H) f p) = φ (holonomy A γ s t p) := by
  by_cases hts : γ t = γ s
  · exact holonomy_apply_of_horizontalLift_eq (φ := φ) hfφ
      (hA.fiberwiseMap_horizontalLift hA' hAA' hγ t) hts
  · rw [holonomy_eq_one_of_ne hts, holonomy_eq_one_of_ne hts]
    apply (op_smul_eq_op_smul_iff (x := fiberwiseMap (F := G) (F' := H) f p)).mp
    simpa only [op_one, one_smul] using hfφ 1

end Hom

variable {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle ∞ G Q IB' IG]
  {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q} {h : B → B'}

/-- **Naturality of holonomy.** For a smooth equivariant map `f` of total spaces covering a map `h`
of the bases, let `A'` be a connection form on the target. Suppose the group model is complete,
`γ` is a `C¹` path with `γ t = γ s` and `p` lies over `γ s`. The holonomy of the pulled back
connection `f^* A'` along `γ` based at `p` is the holonomy of `A'` along `h ∘ γ` based at `f p`. -/
theorem holonomy_mpullback (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x)
    (hfh : ∀ x, proj G Q (f x) = h (proj G P x)) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy (SmoothForm.mpullback f hf A') γ s t p = holonomy A' (h ∘ γ) s t (f p) :=
  ((hA'.mpullback hf hfg).holonomy_apply_of_mfderiv_mem hA' (hf.mdifferentiable (by simp))
    (φ := id) (fun g ↦ hfg g p) hfh
    hf.mfderiv_mem_horizontalDistribution_of_mem_mpullback hγ hp hts).symm

end Naturality

omit [CompleteSpace EG] in
/-- **Gauge covariance of holonomy.** For a gauge function `u`, the holonomy of the gauge
transformed connection `Φ_u^* A`, with `Φ_u(x) = x · u(x)`, based at `p`, is the conjugate
`u(p)⁻¹ hol_p u(p)` of the holonomy of `A` based at `p`. -/
theorem holonomy_mpullback_gaugeMap (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G}
    (hu : u ∈ gaugeGroup G P IB IG) :
    holonomy (SmoothForm.mpullback (gaugeMap u)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) A) γ s t p =
      (u p)⁻¹ * holonomy A γ s t p * u p := by
  rw [← hA.holonomy_op_smul, ← gaugeMap_apply]
  by_cases hts : γ t = γ s
  case neg => rw [holonomy_eq_one_of_ne hts, holonomy_eq_one_of_ne hts]
  have compare (v : gaugeGroup G P IB IG)
      {D D' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hD : IsConnectionForm D)
      (hv : SmoothForm.mpullback (gaugeMap v)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)) D = D')
      {q : ManifoldTotalSpace G P} (hq : ∀ τ, proj G P (horizontalLift D' γ s q τ) = γ τ) :
      holonomy D' γ s t q = holonomy D γ s t (gaugeMap v q) := by
    subst D'
    have hd := contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)
    have he := apply_horizontalLift_of_proj_of_mfderiv_mem (h := id) hD
      (hd.mdifferentiable (by simp)) (proj_gaugeMap (v : ManifoldTotalSpace G P → G))
      hd.mfderiv_mem_horizontalDistribution_of_mem_mpullback hq t
    rw [id_comp] at he
    exact (holonomy_apply_of_horizontalLift_eq (φ := id)
      (fun g ↦ gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup v.property) g q) he hts).symm
  let v : gaugeGroup G P IB IG := ⟨u, hu⟩
  let A' := SmoothForm.mpullback (gaugeMap u)
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) A
  rcases proj_horizontalLift_or_eq_const A' γ s p with h | h
  · exact compare v hA rfl h
  rcases proj_horizontalLift_or_eq_const A γ s (gaugeMap u p) with h' | h'
  · have hA' : IsConnectionForm A' := hA.mpullback _
      (gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup hu))
    have hi := compare v⁻¹ hA' (mpullback_gaugeMap_inv_mpullback_gaugeMap v A) h'
    rw [InvMemClass.coe_inv, gaugeMap_inv_gaugeMap] at hi
    exact hi.symm
  · exact (holonomy_eq_of_horizontalLift_eq (g := 1) (by rw [h, op_one, one_smul])).trans
      (holonomy_eq_of_horizontalLift_eq (by rw [h', op_one, one_smul])).symm

omit [CompleteSpace EG] in
/-- **The stabilizer of a connection centralizes its holonomy.** A gauge function fixing the
connection form `A` takes at every point `p` a value commuting with every holonomy of `A` based
at `p`. -/
theorem commute_holonomy_of_mem_gaugeStabilizer (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) :
    Commute ((u : ManifoldTotalSpace G P → G) p) (holonomy A γ s t p) := by
  have h := hA.holonomy_mpullback_gaugeMap (γ := γ) (s := s) (t := t) (p := p) u.property
  rw [mem_gaugeStabilizer_iff.1 hu, mul_assoc, eq_inv_mul_iff_mul_eq] at h
  exact h

end IsConnectionForm

namespace IsHorizontalSectionOn

variable {σ : B → ManifoldTotalSpace G P} {U : Set B}

/-- A principal connection has trivial holonomy along paths whose segment between the two times
stays in the open domain of a horizontal local section. If the lift projects, a smooth change of
time confines the path to this interval without changing the transport. In the fallback case
the lift is constant. -/
theorem holonomy_eq_one (hs : IsHorizontalSectionOn A σ U) (hA : IsConnectionForm A)
    (hU : IsOpen U) {t₀ t : ℝ} (hγU : Set.MapsTo γ (Set.uIcc t₀ t) U)
    {p : ManifoldTotalSpace G P} : holonomy A γ t₀ t p = 1 := by
  by_cases hts : γ t = γ t₀
  case neg => exact holonomy_eq_one_of_ne hts
  rcases proj_horizontalLift_or_eq_const A γ t₀ p with h | h
  case inr => exact holonomy_eq_of_horizontalLift_eq (by rw [h, op_one, one_smul])
  have hp := h t₀
  rw [horizontalLift_self] at hp
  have hγ : MDifferentiable 𝓘(ℝ, ℝ) IB γ := by
    rw [← show proj G P ∘ horizontalLift A γ t₀ p = γ from funext h]
    exact (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).mdifferentiable (by simp)
      |>.comp (mdifferentiable_horizontalLift A γ t₀ p)
  let δ := γ ∘ fun u ↦ t₀ + (t - t₀) * Real.smoothTransition u
  have hδ : MDifferentiable 𝓘(ℝ, ℝ) IB δ :=
    hγ.comp (Differentiable.mdifferentiable (by fun_prop))
  have hδU (u : ℝ) : δ u ∈ U := hγU (add_sub_mul_smoothTransition_mem_uIcc t₀ t u)
  have hs₀ := hs.proj_apply _ (hγU Set.left_mem_uIcc)
  obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G (hs₀.trans hp.symm)
  refine holonomy_eq_of_horizontalLift_eq ?_
  rw [hA.horizontalLift_eq_comp_smoothTransition_of_proj (t₀ := t₀) (fun u _ ↦ h u),
    horizontalLift_self, op_one, one_smul]
  have he := congrFun ((hs.op_smul hA hU g).horizontalLift_eq_comp hA hU hδ hδU 0) 1
  simpa [δ, hts] using he

end IsHorizontalSectionOn

end PrincipalBundle

end TauCeti
