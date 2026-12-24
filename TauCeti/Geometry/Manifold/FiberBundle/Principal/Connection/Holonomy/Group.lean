/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat

/-!
# The holonomy group and the restricted holonomy group

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` and let `x₀` be a point of
the total space. The based holonomies `hol_(x₀)(γ)` of `A` along the `C²` loops `γ` at the base
point of `x₀` (`TauCeti.PrincipalBundle.holonomySet`) form a subgroup of `G`, the **holonomy
group** `TauCeti.PrincipalBundle.holonomyGroup A x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.coe_holonomyGroup`). Those along the loops which are
null-homotopic, that is whose loop class `TauCeti.FundamentalGroup.ofCurve` in `π₁(B)` is trivial,
form the **restricted holonomy group** `TauCeti.PrincipalBundle.restrictedHolonomyGroup A x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.coe_restrictedHolonomyGroup`).

Every loop may be reparametrized to rest at the base point outside `[0, 1]` without changing its
holonomy or its loop class. Holonomy turns the concatenation of two such loops into the product
in the order `hol(γ₁ then γ₂) = hol(γ₂) hol(γ₁)`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_curveConcat`), the order in which Mathlib
multiplies loop classes, and running a loop backwards inverts its holonomy. This gives the group
laws.

The two groups have the standard properties (Kobayashi–Nomizu I, Ch. II, Proposition 4.1 and
Theorem 4.2):

* the restricted holonomy group is a normal subgroup of the holonomy group
  (`TauCeti.PrincipalBundle.IsConnectionForm.restrictedHolonomyGroup_le_holonomyGroup`,
  `TauCeti.PrincipalBundle.IsConnectionForm.normal_restrictedHolonomyGroup_subgroupOf`);
* changing the point of the fibre conjugates them, `Hol(x₀ · g) = g⁻¹ Hol(x₀) g`
  (`TauCeti.PrincipalBundle.IsConnectionForm.holonomyGroup_op_smul`,
  `TauCeti.PrincipalBundle.IsConnectionForm.restrictedHolonomyGroup_op_smul`);
* the holonomy group does not change along horizontal lifts
  (`TauCeti.PrincipalBundle.IsConnectionForm.holonomyGroup_horizontalLift`), so over a connected
  base the holonomy groups at all points are conjugate
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_holonomyGroup_eq_smul`);
* the holonomy group is trivial when there is a global horizontal section
  (`TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomyGroup_eq_bot`), and the restricted
  holonomy group of a flat connection over a base without boundary is trivial
  (`TauCeti.PrincipalBundle.IsConnectionForm.restrictedHolonomyGroup_eq_bot`).

Only the subgroups of `G` are constructed here: their immersed Lie subgroup structure is not.

## Main definitions

* `TauCeti.PrincipalBundle.holonomyGroup A x₀`: the holonomy group of `A` at `x₀`.
* `TauCeti.PrincipalBundle.restrictedHolonomySet A x₀`: the set of holonomies of `A` along
  null-homotopic `C²` loops, based at `x₀`.
* `TauCeti.PrincipalBundle.restrictedHolonomyGroup A x₀`: the restricted holonomy group of `A` at
  `x₀`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §4 (the holonomy group and the restricted holonomy group, Proposition 4.1 and
  Theorem 4.2).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.7 (holonomy groups of principal connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Pointwise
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

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The **holonomy group** of `A` at a point `x₀` of the total space: the subgroup of `G` generated
by the holonomies of `A` along the `C²` loops at the base point of `x₀`
(`TauCeti.PrincipalBundle.holonomySet`). For a connection form these holonomies already form a
subgroup (`TauCeti.PrincipalBundle.IsConnectionForm.coe_holonomyGroup`). -/
def holonomyGroup (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) : Subgroup G :=
  Subgroup.closure (holonomySet A x₀)

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The set of **holonomies along null-homotopic loops** of `A` at `x₀`: the holonomies
`hol_(x₀)(γ)` (`TauCeti.PrincipalBundle.holonomy`) of `A` along the `C²` loops `γ` at the base
point of `x₀`, from a time `s` to a time `t`, whose loop class
`TauCeti.FundamentalGroup.ofCurve` in the fundamental group of the base is trivial. -/
def restrictedHolonomySet (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) : Set G :=
  {h | ∃ (γ : ℝ → B) (s t : ℝ) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hs : γ s = proj G P x₀)
      (ht : γ t = proj G P x₀), FundamentalGroup.ofCurve hγ.continuous hs ht = 1 ∧
      holonomy A γ s t x₀ = h}

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- An element of `G` is a holonomy of `A` along a null-homotopic loop at `x₀` when it is the
holonomy based at `x₀` of a `C²` loop at the base point of `x₀` with trivial loop class. -/
@[simp]
theorem mem_restrictedHolonomySet {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x₀ : ManifoldTotalSpace G P} {h : G} :
    h ∈ restrictedHolonomySet A x₀ ↔ ∃ (γ : ℝ → B) (s t : ℝ) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
      (hs : γ s = proj G P x₀) (ht : γ t = proj G P x₀),
      FundamentalGroup.ofCurve hγ.continuous hs ht = 1 ∧ holonomy A γ s t x₀ = h :=
  Iff.rfl

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The **restricted holonomy group** of `A` at a point `x₀` of the total space: the subgroup of
`G` generated by the holonomies of `A` along the null-homotopic `C²` loops at the base point of
`x₀` (`TauCeti.PrincipalBundle.restrictedHolonomySet`). For a connection form these holonomies
already form a subgroup (`TauCeti.PrincipalBundle.IsConnectionForm.coe_restrictedHolonomyGroup`).
-/
def restrictedHolonomyGroup (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) : Subgroup G :=
  Subgroup.closure (restrictedHolonomySet A x₀)

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The holonomy of a `C²` loop at the base point of `x₀`, based at `x₀`, lies in the holonomy
group at `x₀`. -/
theorem holonomy_mem_holonomyGroup {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x₀ : ManifoldTotalSpace G P} {γ : ℝ → B} {s t : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hs : γ s = proj G P x₀) (hts : γ t = γ s) : holonomy A γ s t x₀ ∈ holonomyGroup A x₀ :=
  Subgroup.subset_closure (mem_holonomySet.2 ⟨γ, s, t, hγ, hs, hts, rfl⟩)

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The holonomy of a null-homotopic `C²` loop at the base point of `x₀`, based at `x₀`, lies in
the restricted holonomy group at `x₀`. -/
theorem holonomy_mem_restrictedHolonomyGroup
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}
    {γ : ℝ → B} {s t : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hs : γ s = proj G P x₀)
    (ht : γ t = proj G P x₀) (h : FundamentalGroup.ofCurve hγ.continuous hs ht = 1) :
    holonomy A γ s t x₀ ∈ restrictedHolonomyGroup A x₀ :=
  Subgroup.subset_closure ⟨γ, s, t, hγ, hs, ht, h, rfl⟩

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [PrincipalBundle G P] in
/-- The restricted holonomy group is contained in the holonomy group. -/
theorem restrictedHolonomyGroup_le_holonomyGroup
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x₀ : ManifoldTotalSpace G P) :
    restrictedHolonomyGroup A x₀ ≤ holonomyGroup A x₀ :=
  Subgroup.closure_mono fun _ ⟨γ, s, t, hγ, hs, ht, _, hh⟩ ↦
    mem_holonomySet.2 ⟨γ, s, t, hγ, hs, ht.trans hs.symm, hh⟩

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}

/-! ### Loops resting outside `[0, 1]` -/

/-- **Normal form of loops.** A `C²` loop `γ` at `b` between the times `s` and `t` may be
reparametrized to a `C²` loop resting at `b` outside `[0, 1]`, with the same holonomy from time `0`
to time `1` based at every point over `b`, and the same loop class. -/
private theorem exists_rest (hA : IsConnectionForm A) {γ : ℝ → B} {s t : ℝ} {b : B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hs : γ s = b) (ht : γ t = b) :
    ∃ (σ : ℝ → B) (hσ : ContMDiff 𝓘(ℝ, ℝ) IB 2 σ) (h₀ : ∀ τ ≤ 0, σ τ = b)
      (h₁ : ∀ τ, 1 ≤ τ → σ τ = b),
      (∀ p, proj G P p = b → holonomy A σ 0 1 p = holonomy A γ s t p) ∧
      FundamentalGroup.ofCurve hσ.continuous (h₀ 0 le_rfl) (h₁ 1 le_rfl) =
        FundamentalGroup.ofCurve hγ.continuous hs ht := by
  have hφ : ContDiff ℝ 2 fun τ ↦ s + Real.smoothTransition τ * (t - s) :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  refine ⟨_, hγ.comp_smoothTransition s t,
    fun τ hτ ↦ (comp_smoothTransition_of_nonpos γ s t hτ).trans hs,
    fun τ hτ ↦ (comp_smoothTransition_of_one_le γ s t hτ).trans ht, fun p hp ↦ ?_, ?_⟩
  · rw [hA.holonomy_comp hγ hφ (by simpa [hs] using hp)]
    simp
  · rw [FundamentalGroup.ofCurve_comp hγ.continuous hφ.continuous]
    congr 1 <;> simp

/-- **Holonomy of a concatenation of loops.** Let `γ₁` and `γ₂` be `C²` loops at the base point of
`p`, the first resting there from time `1` on and the second up to time `0`. The holonomy of their
concatenation `TauCeti.curveConcat γ₁ γ₂` from time `0` to time `1`, based at `p`, is the product
`hol_p(γ₂) hol_p(γ₁)`, in the order of Mathlib's convention `p * q = q.trans p` for loops. -/
theorem holonomy_curveConcat (hA : IsConnectionForm A) {γ₁ γ₂ : ℝ → B}
    {p : ManifoldTotalSpace G P} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₂) (h₁ : ∀ t, 1 ≤ t → γ₁ t = proj G P p)
    (h₂ : ∀ t ≤ 0, γ₂ t = proj G P p) (h₁₀ : γ₁ 0 = proj G P p) (h₂₁ : γ₂ 1 = proj G P p) :
    holonomy A (curveConcat γ₁ γ₂) 0 1 p = holonomy A γ₂ 0 1 p * holonomy A γ₁ 0 1 p := by
  rw [hA.holonomy_eq_iff (hγ₁.curveConcat hγ₂ h₁ h₂) (by rw [curveConcat_zero, h₁₀])
      (by rw [curveConcat_one, curveConcat_zero, h₁₀, h₂₁]),
    hA.horizontalLift_curveConcat hγ₁ hγ₂ h₁ h₂ h₁₀.symm,
    hA.horizontalLift_eq_op_holonomy_smul hγ₁ h₁₀.symm ((h₁ 1 le_rfl).trans h₁₀.symm),
    hA.horizontalLift_op_smul hγ₂ (h₂ 0 le_rfl).symm]
  beta_reduce
  rw [hA.horizontalLift_eq_op_holonomy_smul hγ₂ (h₂ 0 le_rfl).symm (h₂₁.trans (h₂ 0 le_rfl).symm),
    smul_smul, ← op_mul]

/-- **Holonomy of a reversed loop.** Running a `C²` loop resting outside `[0, 1]` backwards over
`[0, 1]` inverts its holonomy. -/
private theorem holonomy_comp_one_sub (hA : IsConnectionForm A) {γ : ℝ → B}
    {p : ManifoldTotalSpace G P} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (h₀ : γ 0 = proj G P p)
    (h₁ : γ 1 = proj G P p) :
    holonomy A (γ ∘ fun t ↦ 1 - t) 0 1 p = (holonomy A γ 0 1 p)⁻¹ := by
  rw [hA.holonomy_comp hγ (by fun_prop) (by simpa using h₁.symm), sub_zero, sub_self,
    hA.holonomy_symm hγ h₀.symm (h₁.trans h₀.symm)]

/-- The holonomies along loops at `x₀` are those along loops resting at the base point of `x₀`
outside `[0, 1]`, from time `0` to time `1`. -/
private theorem exists_rest_of_mem_holonomySet (hA : IsConnectionForm A) {h : G}
    (hh : h ∈ holonomySet A x₀) :
    ∃ σ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 σ ∧ (∀ τ ≤ 0, σ τ = proj G P x₀) ∧
      (∀ τ, 1 ≤ τ → σ τ = proj G P x₀) ∧ holonomy A σ 0 1 x₀ = h := by
  obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 hh
  obtain ⟨σ, hσ, h₀, h₁, hhol, -⟩ := hA.exists_rest hγ hs (hts.trans hs)
  exact ⟨σ, hσ, h₀, h₁, hhol x₀ rfl⟩

/-- The holonomies along null-homotopic loops at `x₀` are those along null-homotopic loops
resting at the base point of `x₀` outside `[0, 1]`, from time `0` to time `1`. -/
private theorem exists_rest_of_mem_restrictedHolonomySet (hA : IsConnectionForm A) {h : G}
    (hh : h ∈ restrictedHolonomySet A x₀) :
    ∃ (σ : ℝ → B) (hσ : ContMDiff 𝓘(ℝ, ℝ) IB 2 σ) (h₀ : ∀ τ ≤ 0, σ τ = proj G P x₀)
      (h₁ : ∀ τ, 1 ≤ τ → σ τ = proj G P x₀),
      FundamentalGroup.ofCurve hσ.continuous (h₀ 0 le_rfl) (h₁ 1 le_rfl) = 1 ∧
        holonomy A σ 0 1 x₀ = h := by
  obtain ⟨γ, s, t, hγ, hs, ht, hcl, rfl⟩ := hh
  obtain ⟨σ, hσ, h₀, h₁, hhol, hσcl⟩ := hA.exists_rest hγ hs ht
  exact ⟨σ, hσ, h₀, h₁, hσcl.trans hcl, hhol x₀ rfl⟩

/-- The concatenation of two curves resting at `b` outside `[0, 1]` rests at `b` outside
`[0, 1]`. -/
private theorem curveConcat_rest {X : Type*} {γ₁ γ₂ : ℝ → X} {b : X} (h₁₀ : ∀ τ ≤ 0, γ₁ τ = b)
    (h₂₁ : ∀ τ, 1 ≤ τ → γ₂ τ = b) :
    (∀ τ ≤ 0, curveConcat γ₁ γ₂ τ = b) ∧ ∀ τ, 1 ≤ τ → curveConcat γ₁ γ₂ τ = b :=
  ⟨fun τ hτ ↦ by rw [curveConcat_of_le (by linarith)]; exact h₁₀ _ (by linarith),
    fun τ hτ ↦ by rw [curveConcat_of_lt (by linarith)]; exact h₂₁ _ (by linarith)⟩

/-! ### The group laws -/

/-- For a connection form, the holonomies along loops at `x₀` form a subgroup of `G`: the holonomy
group at `x₀` is the set `TauCeti.PrincipalBundle.holonomySet A x₀`. -/
theorem coe_holonomyGroup (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    (holonomyGroup A x₀ : Set G) = holonomySet A x₀ := by
  let H : Subgroup G :=
    { carrier := holonomySet A x₀
      mul_mem' := fun {a b} ha hb ↦ by
        obtain ⟨γ₁, hγ₁, h₁₀, h₁₁, rfl⟩ := hA.exists_rest_of_mem_holonomySet ha
        obtain ⟨γ₂, hγ₂, h₂₀, h₂₁, rfl⟩ := hA.exists_rest_of_mem_holonomySet hb
        rw [← hA.holonomy_curveConcat hγ₂ hγ₁ h₂₁ h₁₀ (h₂₀ 0 le_rfl) (h₁₁ 1 le_rfl)]
        exact mem_holonomySet.2 ⟨_, 0, 1, hγ₂.curveConcat hγ₁ h₂₁ h₁₀,
          (curveConcat_rest h₂₀ h₁₁).1 0 le_rfl,
          ((curveConcat_rest h₂₀ h₁₁).2 1 le_rfl).trans
            ((curveConcat_rest h₂₀ h₁₁).1 0 le_rfl).symm, rfl⟩
      one_mem' := mem_holonomySet.2 ⟨fun _ ↦ proj G P x₀, 0, 0, contMDiff_const, rfl, rfl,
        hA.holonomy_self contMDiff_const rfl⟩
      inv_mem' := fun {a} ha ↦ by
        obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 ha
        exact mem_holonomySet.2 ⟨γ, t, s, hγ, hts.trans hs, hts.symm,
          hA.holonomy_symm hγ hs.symm hts⟩ }
  exact congrArg SetLike.coe (Subgroup.closure_eq H)

/-- For a connection form, an element of `G` lies in the holonomy group at `x₀` exactly when it
is the holonomy of a `C²` loop at the base point of `x₀`, based at `x₀`. -/
theorem mem_holonomyGroup (hA : IsConnectionForm A) {h : G} :
    h ∈ holonomyGroup A x₀ ↔ h ∈ holonomySet A x₀ := by
  rw [← SetLike.mem_coe, hA.coe_holonomyGroup]

/-- For a connection form, the holonomies along null-homotopic loops at `x₀` form a subgroup of
`G`: the restricted holonomy group at `x₀` is the set
`TauCeti.PrincipalBundle.restrictedHolonomySet A x₀`. -/
theorem coe_restrictedHolonomyGroup (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    (restrictedHolonomyGroup A x₀ : Set G) = restrictedHolonomySet A x₀ := by
  let H : Subgroup G :=
    { carrier := restrictedHolonomySet A x₀
      mul_mem' := fun {a b} ha hb ↦ by
        obtain ⟨γ₁, hγ₁, h₁₀, h₁₁, hcl₁, rfl⟩ := hA.exists_rest_of_mem_restrictedHolonomySet ha
        obtain ⟨γ₂, hγ₂, h₂₀, h₂₁, hcl₂, rfl⟩ := hA.exists_rest_of_mem_restrictedHolonomySet hb
        rw [← hA.holonomy_curveConcat hγ₂ hγ₁ h₂₁ h₁₀ (h₂₀ 0 le_rfl) (h₁₁ 1 le_rfl)]
        refine ⟨_, 0, 1, hγ₂.curveConcat hγ₁ h₂₁ h₁₀, (curveConcat_rest h₂₀ h₁₁).1 0 le_rfl,
          (curveConcat_rest h₂₀ h₁₁).2 1 le_rfl, ?_, rfl⟩
        rw [FundamentalGroup.ofCurve_curveConcat hγ₂.continuous hγ₁.continuous h₂₁ h₁₀
          (h₂₀ 0 le_rfl) (h₁₁ 1 le_rfl), hcl₁, hcl₂, mul_one]
      one_mem' := ⟨fun _ ↦ proj G P x₀, 0, 0, contMDiff_const, rfl, rfl,
        FundamentalGroup.ofCurve_self _ _, hA.holonomy_self contMDiff_const rfl⟩
      inv_mem' := fun {a} ha ↦ by
        obtain ⟨γ, s, t, hγ, hs, ht, hcl, rfl⟩ := ha
        exact ⟨γ, t, s, hγ, ht, hs, by rw [FundamentalGroup.ofCurve_symm _ hs ht, hcl, inv_one],
          hA.holonomy_symm hγ hs.symm (ht.trans hs.symm)⟩ }
  exact congrArg SetLike.coe (Subgroup.closure_eq H)

/-- For a connection form, an element of `G` lies in the restricted holonomy group at `x₀` exactly
when it is the holonomy of a null-homotopic `C²` loop at the base point of `x₀`, based at `x₀`. -/
theorem mem_restrictedHolonomyGroup (hA : IsConnectionForm A) {h : G} :
    h ∈ restrictedHolonomyGroup A x₀ ↔ h ∈ restrictedHolonomySet A x₀ := by
  rw [← SetLike.mem_coe, hA.coe_restrictedHolonomyGroup]

/-- **The restricted holonomy group is normal in the holonomy group.** Conjugating a holonomy
along a null-homotopic loop by any holonomy gives a holonomy along a null-homotopic loop. -/
theorem mul_mul_inv_mem_restrictedHolonomyGroup (hA : IsConnectionForm A) {h k : G}
    (hh : h ∈ restrictedHolonomyGroup A x₀) (hk : k ∈ holonomyGroup A x₀) :
    k * h * k⁻¹ ∈ restrictedHolonomyGroup A x₀ := by
  obtain ⟨δ, hδ, hδ₀, hδ₁, hcl, rfl⟩ :=
    hA.exists_rest_of_mem_restrictedHolonomySet ((hA.mem_restrictedHolonomyGroup).1 hh)
  obtain ⟨γ, hγ, hγ₀, hγ₁, rfl⟩ := hA.exists_rest_of_mem_holonomySet ((hA.mem_holonomyGroup).1 hk)
  -- The loop runs backwards along `γ`, then along `δ`, then along `γ`.
  set γ' : ℝ → B := γ ∘ fun t ↦ 1 - t
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ' := hγ.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  have hγ'₀ : ∀ τ ≤ 0, γ' τ = proj G P x₀ := fun τ hτ ↦ hγ₁ _ (by linarith)
  have hγ'₁ : ∀ τ, 1 ≤ τ → γ' τ = proj G P x₀ := fun τ hτ ↦ hγ₀ _ (by linarith)
  obtain ⟨hε₀, hε₁⟩ := curveConcat_rest hγ'₀ hδ₁
  have hε := hγ'.curveConcat hδ hγ'₁ hδ₀
  obtain ⟨hℓ₀, hℓ₁⟩ := curveConcat_rest hε₀ hγ₁
  have hcl' : FundamentalGroup.ofCurve hγ'.continuous (hγ'₀ 0 le_rfl) (hγ'₁ 1 le_rfl) =
      (FundamentalGroup.ofCurve hγ.continuous (hγ₀ 0 le_rfl) (hγ₁ 1 le_rfl))⁻¹ := by
    refine (FundamentalGroup.ofCurve_comp hγ.continuous (φ := fun t ↦ 1 - t) (by fun_prop)
      (hγ'₀ 0 le_rfl) (hγ'₁ 1 le_rfl)).trans ?_
    rw [← FundamentalGroup.ofCurve_symm]
    congr 1 <;> norm_num
  refine (hA.mem_restrictedHolonomyGroup).2 ⟨_, 0, 1, hε.curveConcat hγ hε₁ hγ₀,
    hℓ₀ 0 le_rfl, hℓ₁ 1 le_rfl, ?_, ?_⟩
  · rw [FundamentalGroup.ofCurve_curveConcat hε.continuous hγ.continuous hε₁ hγ₀ (hε₀ 0 le_rfl)
      (hγ₁ 1 le_rfl), FundamentalGroup.ofCurve_curveConcat hγ'.continuous hδ.continuous hγ'₁ hδ₀
      (hγ'₀ 0 le_rfl) (hδ₁ 1 le_rfl), hcl, hcl', one_mul, mul_inv_cancel]
  · rw [hA.holonomy_curveConcat hε hγ hε₁ hγ₀ (hε₀ 0 le_rfl) (hγ₁ 1 le_rfl),
      hA.holonomy_curveConcat hγ' hδ hγ'₁ hδ₀ (hγ'₀ 0 le_rfl) (hδ₁ 1 le_rfl),
      hA.holonomy_comp_one_sub hγ (hγ₀ 0 le_rfl) (hγ₁ 1 le_rfl), mul_assoc]

/-- **The restricted holonomy group is a normal subgroup of the holonomy group.** -/
theorem normal_restrictedHolonomyGroup_subgroupOf (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) :
    ((restrictedHolonomyGroup A x₀).subgroupOf (holonomyGroup A x₀)).Normal :=
  (Subgroup.normal_subgroupOf_iff (restrictedHolonomyGroup_le_holonomyGroup A x₀)).2
    fun _ _ hh hk ↦ hA.mul_mul_inv_mem_restrictedHolonomyGroup hh hk

/-! ### Change of the point of the fibre -/

/-- **Change of the point of the fibre**: the holonomy group at `x₀ · g` is the conjugate
`g⁻¹ Hol(x₀) g` of the holonomy group at `x₀`. -/
theorem holonomyGroup_op_smul (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) (g : G) :
    holonomyGroup A (op g • x₀) = MulAut.conj g⁻¹ • holonomyGroup A x₀ := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
    MulAut.conj_apply, hA.mem_holonomyGroup, hA.mem_holonomyGroup]
  have hproj := ManifoldTotalSpace.proj_smul (op g) x₀
  constructor
  · intro hh
    obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 hh
    refine mem_holonomySet.2 ⟨γ, s, t, hγ, hs.trans hproj, hts, ?_⟩
    rw [hA.holonomy_op_smul hγ (hs.trans hproj).symm hts]
    group
  · intro hh
    obtain ⟨γ, s, t, hγ, hs, hts, hk⟩ := mem_holonomySet.1 hh
    refine mem_holonomySet.2 ⟨γ, s, t, hγ, hs.trans hproj.symm, hts, ?_⟩
    rw [hA.holonomy_op_smul hγ hs.symm hts, hk]
    group

/-- **Change of the point of the fibre**: the restricted holonomy group at `x₀ · g` is the
conjugate `g⁻¹ Hol⁰(x₀) g` of the restricted holonomy group at `x₀`. -/
theorem restrictedHolonomyGroup_op_smul (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P)
    (g : G) :
    restrictedHolonomyGroup A (op g • x₀) = MulAut.conj g⁻¹ • restrictedHolonomyGroup A x₀ := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
    MulAut.conj_apply, hA.mem_restrictedHolonomyGroup, hA.mem_restrictedHolonomyGroup]
  have hproj := ManifoldTotalSpace.proj_smul (op g) x₀
  -- Loop classes at equal base points are trivial together.
  have hcl {γ : ℝ → B} (hγ : Continuous γ) {s t : ℝ} {b b' : B} (hb : b = b') (hs : γ s = b)
      (ht : γ t = b) :
      FundamentalGroup.ofCurve hγ hs ht = 1 ↔
        FundamentalGroup.ofCurve hγ (hs.trans hb) (ht.trans hb) = 1 := by
    subst hb
    rfl
  constructor
  · rintro ⟨γ, s, t, hγ, hs, ht, hγcl, rfl⟩
    refine ⟨γ, s, t, hγ, hs.trans hproj, ht.trans hproj,
      (hcl hγ.continuous hproj hs ht).1 hγcl, ?_⟩
    rw [hA.holonomy_op_smul hγ (hs.trans hproj).symm (ht.trans hs.symm)]
    group
  · rintro ⟨γ, s, t, hγ, hs, ht, hγcl, hk⟩
    refine ⟨γ, s, t, hγ, hs.trans hproj.symm, ht.trans hproj.symm,
      (hcl hγ.continuous hproj.symm hs ht).1 hγcl, ?_⟩
    rw [hA.holonomy_op_smul hγ hs.symm (ht.trans hs.symm), hk]
    group

/-! ### Invariance along horizontal lifts -/

/-- Holonomies at the end of the horizontal lift of a path resting outside `[0, 1]` are holonomies
at its start: conjugating a loop at the end by the path gives a loop at the start with the same
holonomy. -/
private theorem holonomySet_horizontalLift_subset_of_rest (hA : IsConnectionForm A) {σ : ℝ → B}
    (hσ : ContMDiff 𝓘(ℝ, ℝ) IB 2 σ) (h₀ : ∀ τ ≤ 0, σ τ = proj G P x₀) {b : B}
    (h₁ : ∀ τ, 1 ≤ τ → σ τ = b) : holonomySet A (horizontalLift A σ 0 x₀ 1) ⊆ holonomySet A x₀ := by
  set y := horizontalLift A σ 0 x₀ 1 with hydef
  have hy : proj G P y = b := (hA.proj_horizontalLift hσ (h₀ 0 le_rfl).symm 1).trans (h₁ 1 le_rfl)
  have h₁' : ∀ τ, 1 ≤ τ → σ τ = proj G P y := fun τ hτ ↦ (h₁ τ hτ).trans hy.symm
  intro h hh
  obtain ⟨δ, hδ, hδ₀, hδ₁, rfl⟩ := hA.exists_rest_of_mem_holonomySet hh
  -- Run along `σ` and then along `δ`: this path ends at the base point of `y`, where it rests.
  have hε := hσ.curveConcat hδ h₁' hδ₀
  have hε₁ : ∀ τ, 1 ≤ τ → curveConcat σ δ τ = proj G P y := fun τ hτ ↦ by
    rw [curveConcat_of_lt (by linarith)]
    exact hδ₁ _ (by linarith)
  have hε₀ : curveConcat σ δ 0 = proj G P x₀ := by rw [curveConcat_zero, h₀ 0 le_rfl]
  -- Transport along it is transport along `σ` followed by the holonomy of `δ` at `y`, and also
  -- transport along `σ` followed by the holonomy at `x₀` of the loop out along it and back along
  -- `σ`.
  have key := hA.horizontalLift_eq_op_holonomy_curveConcat_smul hε hσ hε₀ hε₁ (h₀ 0 le_rfl) h₁'
  rw [hA.horizontalLift_curveConcat hσ hδ h₁' hδ₀ (h₀ 0 le_rfl).symm, ← hydef,
    hA.horizontalLift_eq_op_holonomy_smul hδ (hδ₀ 0 le_rfl).symm
      ((hδ₁ 1 le_rfl).trans (hδ₀ 0 le_rfl).symm), op_smul_eq_op_smul_iff] at key
  rw [key]
  exact mem_holonomySet.2 ⟨_, 0, 1, hε.curveConcat_reverse hσ hε₁ h₁',
    by rw [curveConcat_zero, hε₀],
    by rw [curveConcat_one, curveConcat_zero, sub_self, hε₀, h₀ 0 le_rfl], rfl⟩

/-- **The holonomy group does not change along horizontal lifts**: for a `C²` path `γ` and a point
`x₀` over `γ s`, the holonomy group at the parallel transport of `x₀` along `γ` from time `s` to
time `t` is the holonomy group at `x₀`. -/
theorem holonomyGroup_horizontalLift (hA : IsConnectionForm A) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ} (hx₀ : proj G P x₀ = γ s) (t : ℝ) :
    holonomyGroup A (horizontalLift A γ s x₀ t) = holonomyGroup A x₀ := by
  have key {p : ManifoldTotalSpace G P} {s : ℝ} (hp : proj G P p = γ s) (t : ℝ) :
      holonomySet A (horizontalLift A γ s p t) ⊆ holonomySet A p := by
    rw [← hA.horizontalLift_comp_smoothTransition hγ hp t]
    exact hA.holonomySet_horizontalLift_subset_of_rest (hγ.comp_smoothTransition s t)
      (fun τ hτ ↦ (comp_smoothTransition_of_nonpos γ s t hτ).trans hp.symm)
      fun τ hτ ↦ comp_smoothTransition_of_one_le γ s t hτ
  refine congrArg Subgroup.closure (subset_antisymm (key hx₀ t) ?_)
  have h := key (hA.proj_horizontalLift hγ hx₀ t) s
  rwa [hA.horizontalLift_horizontalLift hγ hx₀ t, hA.horizontalLift_self hγ hx₀] at h

/-- **Over a connected base the holonomy groups are conjugate**: for any two points `x₀` and `y` of
the total space, the holonomy group at `y` is a conjugate `g Hol(x₀) g⁻¹` of the holonomy group at
`x₀`. -/
theorem exists_holonomyGroup_eq_smul [PreconnectedSpace B] (hA : IsConnectionForm A)
    (x₀ y : ManifoldTotalSpace G P) :
    ∃ g : G, holonomyGroup A y = MulAut.conj g • holonomyGroup A x₀ := by
  obtain ⟨γ, hγ, h₀, h₁⟩ := exists_contMDiff_curve (I := IB) (n := 2) (proj G P x₀) (proj G P y)
  have hz : proj G P (horizontalLift A γ 0 x₀ 1) = proj G P y :=
    (hA.proj_horizontalLift hγ (h₀ 0 le_rfl).symm 1).trans (h₁ 1 le_rfl)
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq hz
  exact ⟨g⁻¹, by
    rw [hA.holonomyGroup_op_smul, hA.holonomyGroup_horizontalLift hγ (h₀ 0 le_rfl).symm]⟩

end IsConnectionForm

/-- **A global horizontal section has trivial holonomy**: if `A` has a horizontal section over the
whole base, its holonomy group at every point is trivial. -/
theorem IsHorizontalSectionOn.holonomyGroup_eq_bot
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {σ : B → ManifoldTotalSpace G P}
    (hσ : IsHorizontalSectionOn A σ univ) (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    holonomyGroup A x₀ = ⊥ := by
  rw [holonomyGroup, Subgroup.closure_eq_bot_iff]
  intro _ hh
  obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 hh
  exact mem_singleton_iff.2 (hσ.holonomy_eq_one hA isOpen_univ hγ (fun _ ↦ mem_univ _) hts hs.symm)

section Flat

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **A flat connection has trivial restricted holonomy**: over a base without boundary, the
holonomy of a flat connection along a null-homotopic `C²` loop is trivial. -/
theorem IsConnectionForm.restrictedHolonomyGroup_eq_bot
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) (x₀ : ManifoldTotalSpace G P) :
    restrictedHolonomyGroup A x₀ = ⊥ := by
  rw [restrictedHolonomyGroup, Subgroup.closure_eq_bot_iff]
  intro _ hh
  obtain ⟨σ, hσ, h₀, h₁, hcl, rfl⟩ := hA.exists_rest_of_mem_restrictedHolonomySet hh
  -- The loop class of `σ` is trivial, so `σ` is homotopic to the constant loop.
  rw [FundamentalGroup.ofCurve_eq_fromPath, _root_.FundamentalGroup.one_def] at hcl
  rw [mem_singleton_iff, hA.holonomy_eq_holonomy_of_homotopic hF rfl
      (Quotient.exact (congrArg CategoryTheory.End.asHom hcl)) (c' := fun _ ↦ proj G P x₀) hσ
      contMDiff_const (fun τ ↦ by simp [Path.ofLine]) (fun _ ↦ rfl),
    hA.holonomy_const rfl]

end Flat

end PrincipalBundle

end TauCeti
