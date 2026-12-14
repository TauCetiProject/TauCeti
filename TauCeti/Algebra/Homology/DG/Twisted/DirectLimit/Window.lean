/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Hom

/-!
# Action windows of continuation systems and the long exact sequence of a triple

Let `S` be a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`) whose actions
`act i : S.P i → Γ`, in a linear order `Γ`, are not raised by its differentials, continuation
cocycles and some choice of its parametrized cocycles
(`TauCeti.ContinuationSystem.IsActionNonincreasing`). The generators of action `< a` form a
subsystem, and the systems of its subcomplexes and of its quotient complexes, the generators of
action `< a` and of action `≥ a`, again do not raise the restricted actions
(`TauCeti.ContinuationSystem.IsActionNonincreasing.sublevel_toSub`,
`TauCeti.ContinuationSystem.IsActionNonincreasing.sublevel_toQuotient`). So every **action window**
`[a, b)`, the generators of action at least `a` and below `b`
(`TauCeti.ContinuationSystem.IsActionNonincreasing.windowEquiv`), is a continuation system
(`TauCeti.ContinuationSystem.IsActionNonincreasing.window`): the sublevel `b` of the quotient
system of the sublevel `a`. In symplectic homology, for `ε` below every Reeb period, the window
`[−ε, ε)` defines the zero-energy part. The generators of action `≥ ε` define the positive part:
they form the quotient system of the sublevel `ε`, which does not raise the actions by
`TauCeti.ContinuationSystem.IsActionNonincreasing.sublevel_toQuotient`, and which is a window
`[ε, ⊤)` only when `Γ` has a top element. Barraud–Damian–Humilière–Oancea identify the zero-energy
part in their Proposition 3.44 and relate the two parts by the long exact sequence of their
Proposition 3.45.

For `a ≤ b ≤ c` the window `[a, b)` is a subsystem of the window `[a, c)`, with quotient the window
`[b, c)`. The generators of these systems are subtypes of subtypes, so the identification goes
through the isomorphisms of cohomology functors of bijections of the generators preserving all the
data (`TauCeti.ContinuationSystem.homologyIsoOfEquiv`). The result is the **long exact sequence of
the triple** `a ≤ b ≤ c`,
`H^n[a, b) ⟶ H^n[a, c) ⟶ H^n[b, c) ⟶ H^(n+1)[a, b)`, as a sequence of functors on `ι`
(`TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowι_windowπ`,
`TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowπ_windowδ`,
`TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowδ_windowι`), and in the direct limit
when colimits of shape `ι` are exact (`exact_map_colim_windowι_windowπ` and its two companions).
When colimits of shape `ι` are exact, the connecting morphism of a subsystem is an isomorphism in
the direct limit as soon as the direct limit of the whole system vanishes in two consecutive degrees
(`TauCeti.ContinuationSystem.Subsystem.isIso_colimMap_homologyδ`). This criterion concerns a
subsystem and its quotient, not windows: applied to the sublevel `ε`, it identifies the direct limit
of the generators of action `≥ ε` with that of the generators of action `< ε` shifted by one degree
once the direct limit of the whole system vanishes, as the symplectic homology of the ball does.
The generators of action `< ε` are those of the zero-energy part `[−ε, ε)` when all actions are at
least `−ε`.

## Main definitions

* `TauCeti.ContinuationSystem.IsActionNonincreasing.window`: the continuation system of the
  generators of action in `[a, b)`.
* `TauCeti.ContinuationSystem.IsActionNonincreasing.windowEquiv`: its generators are those of `S`
  of action in `[a, b)`.
* `TauCeti.ContinuationSystem.IsActionNonincreasing.windowι`,
  `TauCeti.ContinuationSystem.IsActionNonincreasing.windowπ`,
  `TauCeti.ContinuationSystem.IsActionNonincreasing.windowδ`: the maps of the long exact sequence
  of the triple `a ≤ b ≤ c`.

## Main results

* `TauCeti.ContinuationSystem.IsActionNonincreasing.sublevel_toSub`,
  `TauCeti.ContinuationSystem.IsActionNonincreasing.sublevel_toQuotient`: the systems below and
  above an action level do not raise the actions.
* `TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowι_windowπ`,
  `TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowπ_windowδ`,
  `TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowδ_windowι`: the long exact sequence
  of a triple of action levels.
* `TauCeti.ContinuationSystem.IsActionNonincreasing.exact_map_colim_windowι_windowπ`,
  `TauCeti.ContinuationSystem.IsActionNonincreasing.exact_map_colim_windowπ_windowδ`,
  `TauCeti.ContinuationSystem.IsActionNonincreasing.exact_map_colim_windowδ_windowι`: it stays
  exact in the direct limit when colimits of shape `ι` are exact.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, Proposition 3.44 (the zero-energy
  part) and Proposition 3.45 (the long exact sequence).
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

namespace ContinuationSystem

variable {h : IsDGAlgebra 𝒜 d} {ι : Type w} [Preorder ι]

/-! ### Action windows -/

namespace IsActionNonincreasing

variable {Γ : Type*} [LinearOrder Γ] {S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}
  {act : ∀ i, S.P i → Γ} (hS : S.IsActionNonincreasing act)

/-- A parametrized cocycle of `S` which does not raise the action restricts to one between the
subcomplexes of the generators of action `< a` which does not raise the restricted action. The
equations `h₀` and `h₁` identify the restricted continuation cocycles with the given ones. -/
private theorem exists_restrictSubcomplex (a : Γ) {i j : ι}
    {ν₀ ν₁ : ContinuationCocycle (S.m i) (S.m j)}
    {ν₀' ν₁' : ContinuationCocycle ((hS.sublevel a).toSub.m i) ((hS.sublevel a).toSub.m j)}
    (hν₀ : ∀ x y, x ∈ (hS.sublevel a).carrier i → y ∉ (hS.sublevel a).carrier j → ν₀.ν x y = 0)
    (hν₁ : ∀ x y, x ∈ (hS.sublevel a).carrier i → y ∉ (hS.sublevel a).carrier j → ν₁.ν x y = 0)
    (h₀ : ν₀.restrictSubcomplex _ ((hS.sublevel a).m_eq_zero i) _ ((hS.sublevel a).m_eq_zero j)
      hν₀ = ν₀')
    (h₁ : ν₁.restrictSubcomplex _ ((hS.sublevel a).m_eq_zero i) _ ((hS.sublevel a).m_eq_zero j)
      hν₁ = ν₁')
    (hη : ∃ η : ParametrizedCocycle ν₀ ν₁, ∀ x y, act i x < act j y → η.h x y = 0) :
    ∃ η : ParametrizedCocycle ν₀' ν₁',
      ∀ x y, act i (Subtype.val x) < act j (Subtype.val y) → η.h x y = 0 := by
  subst h₀ h₁
  obtain ⟨η, hη⟩ := hη
  refine ⟨η.restrictSubcomplex _ _ _ _ _ _ fun x y hx hy ↦ hη x y ?_, fun x y hxy ↦ ?_⟩
  · simp only [mem_sublevel_carrier, not_lt] at hx hy
    exact hx.trans_le hy
  · simpa using hη x y hxy

/-- A parametrized cocycle of `S` which does not raise the action restricts to one between the
quotient complexes of the generators of action `≥ a` which does not raise the restricted action.
The equations `h₀` and `h₁` identify the restricted continuation cocycles with the given ones. -/
private theorem exists_restrictQuotient (a : Γ) {i j : ι}
    {ν₀ ν₁ : ContinuationCocycle (S.m i) (S.m j)}
    {ν₀' ν₁' : ContinuationCocycle ((hS.sublevel a).toQuotient.m i)
      ((hS.sublevel a).toQuotient.m j)}
    (hν₀ : ∀ x y, x ∉ ((hS.sublevel a).carrier i)ᶜ → y ∈ ((hS.sublevel a).carrier j)ᶜ →
      ν₀.ν x y = 0)
    (hν₁ : ∀ x y, x ∉ ((hS.sublevel a).carrier i)ᶜ → y ∈ ((hS.sublevel a).carrier j)ᶜ →
      ν₁.ν x y = 0)
    (h₀ : ν₀.restrictQuotient _ ((hS.sublevel a).compl_m_eq_zero i) _
      ((hS.sublevel a).compl_m_eq_zero j) hν₀ = ν₀')
    (h₁ : ν₁.restrictQuotient _ ((hS.sublevel a).compl_m_eq_zero i) _
      ((hS.sublevel a).compl_m_eq_zero j) hν₁ = ν₁')
    (hη : ∃ η : ParametrizedCocycle ν₀ ν₁, ∀ x y, act i x < act j y → η.h x y = 0) :
    ∃ η : ParametrizedCocycle ν₀' ν₁',
      ∀ x y, act i (Subtype.val x) < act j (Subtype.val y) → η.h x y = 0 := by
  subst h₀ h₁
  obtain ⟨η, hη⟩ := hη
  refine ⟨η.restrictQuotient _ _ _ _ _ _ fun x y hx hy ↦ hη x y ?_, fun x y hxy ↦ ?_⟩
  · simp only [Set.mem_compl_iff, mem_sublevel_carrier, not_lt, not_le] at hx hy
    exact hx.trans_le hy
  · simpa using hη x y hxy

/-- **The generators below an action level do not raise the action**: the continuation system of
the subcomplexes of the generators of action `< a` does not raise the restricted actions. -/
theorem sublevel_toSub (a : Γ) :
    (hS.sublevel a).toSub.IsActionNonincreasing fun i x ↦ act i (Subtype.val x) where
  m_eq_zero i x y hxy := (Subsystem.toSub_m_apply _ i x y).trans (hS.m_eq_zero i _ _ hxy)
  ν_eq_zero _ _ hij x y hxy :=
    (Subsystem.toSub_ν_apply _ hij x y).trans (hS.ν_eq_zero hij _ _ hxy)
  exists_refl i := hS.exists_restrictSubcomplex a _ _
    (ContinuationCocycle.restrictSubcomplex_refl h.map_one_eq_zero _ _
      ((hS.sublevel a).refl_ν_eq_zero i)) rfl (hS.exists_refl i)
  exists_comp _ _ _ hij hjk := hS.exists_restrictSubcomplex a _ _
    (ContinuationCocycle.restrictSubcomplex_comp h _ _ _ _ _ _ _ _ _ _
      ((hS.sublevel a).comp_ν_eq_zero hij hjk)) rfl (hS.exists_comp hij hjk)

/-- **The generators above an action level do not raise the action**: the continuation system of
the quotient complexes of the generators of action `≥ a` does not raise the restricted actions. -/
theorem sublevel_toQuotient (a : Γ) :
    (hS.sublevel a).toQuotient.IsActionNonincreasing fun i x ↦ act i (Subtype.val x) where
  m_eq_zero i x y hxy := (Subsystem.toQuotient_m_apply _ i x y).trans (hS.m_eq_zero i _ _ hxy)
  ν_eq_zero _ _ hij x y hxy :=
    (Subsystem.toQuotient_ν_apply _ hij x y).trans (hS.ν_eq_zero hij _ _ hxy)
  exists_refl i := hS.exists_restrictQuotient a _ _
    (ContinuationCocycle.restrictQuotient_refl h.map_one_eq_zero _ _
      ((hS.sublevel a).compl_refl_ν_eq_zero i)) rfl (hS.exists_refl i)
  exists_comp _ _ _ hij hjk := hS.exists_restrictQuotient a _ _
    (ContinuationCocycle.restrictQuotient_comp h _ _ _ _ _ _ _ _ _ _
      ((hS.sublevel a).compl_comp_ν_eq_zero hij hjk)) rfl (hS.exists_comp hij hjk)

/-- The **action window** `[a, b)`: the continuation system of the generators of action at least
`a` and below `b`, the sublevel `b` of the system of the generators of action `≥ a`. -/
@[expose]
def window (a b : Γ) : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι :=
  ((hS.sublevel_toQuotient a).sublevel b).toSub

/-- The entries of the twisting cocycles of an action window are those of the system. -/
@[simp]
theorem window_m_apply (a b : Γ) (i : ι) (x y : (hS.window a b).P i) :
    ((hS.window a b).m i).m x y =
      (S.m i).m (Subtype.val (Subtype.val x)) (Subtype.val (Subtype.val y)) :=
  (Subsystem.toSub_m_apply _ i x y).trans (Subsystem.toQuotient_m_apply _ i _ _)

/-- The entries of the continuation cocycles of an action window are those of the system. -/
@[simp]
theorem window_ν_apply (a b : Γ) {i j : ι} (hij : i ≤ j) (x : (hS.window a b).P i)
    (y : (hS.window a b).P j) :
    ((hS.window a b).ν hij).ν x y =
      (S.ν hij).ν (Subtype.val (Subtype.val x)) (Subtype.val (Subtype.val y)) :=
  (Subsystem.toSub_ν_apply _ hij x y).trans (Subsystem.toQuotient_ν_apply _ hij _ _)

/-- The generators of the action window `[a, b)` at `i` are the generators of `S` of action at
least `a` and below `b`. -/
@[expose, simps]
def windowEquiv (a b : Γ) (i : ι) :
    (hS.window a b).P i ≃ {x : S.P i // a ≤ act i x ∧ act i x < b} where
  toFun y := ⟨Subtype.val (Subtype.val y), by simpa using (Subtype.val y).property,
    by simpa using y.property⟩
  invFun x := ⟨⟨x.val, by simpa using x.property.1⟩,
    (hS.sublevel_toQuotient a).mem_sublevel_carrier.2 x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The action window does not raise the action.** -/
theorem window_isActionNonincreasing (a b : Γ) :
    (hS.window a b).IsActionNonincreasing fun i x ↦ act i (Subtype.val (Subtype.val x)) :=
  (hS.sublevel_toQuotient a).sublevel_toSub b

/-! ### The long exact sequence of a triple of action levels -/

section Triple

variable {a b c : Γ}

/-- The generators of action `< b` of the window `[a, c)` are those of the window `[a, b)`, for
`b ≤ c`. -/
@[simps]
private def windowSubEquiv (hbc : b ≤ c) (i : ι) :
    ((hS.window_isActionNonincreasing a c).sublevel b).toSub.P i ≃ (hS.window a b).P i where
  toFun y := (hS.windowEquiv a b i).symm
    ⟨_, (hS.windowEquiv a c i y.val).property.1, by simpa using y.property⟩
  invFun z := ⟨(hS.windowEquiv a c i).symm
      ⟨_, (hS.windowEquiv a b i z).property.1, (hS.windowEquiv a b i z).property.2.trans_le hbc⟩,
    by simpa using (hS.windowEquiv a b i z).property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The generators of action `≥ b` of the window `[a, c)` are those of the window `[b, c)`, for
`a ≤ b`. -/
@[simps]
private def windowQuotientEquiv (hab : a ≤ b) (i : ι) :
    ((hS.window_isActionNonincreasing a c).sublevel b).toQuotient.P i ≃ (hS.window b c).P i where
  toFun y := (hS.windowEquiv b c i).symm
    ⟨_, by simpa using y.property, (hS.windowEquiv a c i y.val).property.2⟩
  invFun z := ⟨(hS.windowEquiv a c i).symm
      ⟨_, hab.trans (hS.windowEquiv b c i z).property.1, (hS.windowEquiv b c i z).property.2⟩,
    by simpa using (hS.windowEquiv b c i z).property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (hM : IsDGRightModule h ℳ dM)

/-- The cohomology of the generators of action `< b` of the window `[a, c)` is that of the window
`[a, b)`. -/
private noncomputable def windowSubIso (hbc : b ≤ c) (n : ℤ) :
    ((hS.window_isActionNonincreasing a c).sublevel b).toSub.homologyFunctor hM n ≅
      (hS.window a b).homologyFunctor hM n :=
  -- Both sides have the entries of `S` at the same underlying generators.
  homologyIsoOfEquiv (hS.windowSubEquiv hbc) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) hM n

/-- The cohomology of the generators of action `≥ b` of the window `[a, c)` is that of the window
`[b, c)`. -/
private noncomputable def windowQuotientIso (hab : a ≤ b) (n : ℤ) :
    ((hS.window_isActionNonincreasing a c).sublevel b).toQuotient.homologyFunctor hM n ≅
      (hS.window b c).homologyFunctor hM n :=
  -- Both sides have the entries of `S` at the same underlying generators.
  homologyIsoOfEquiv (hS.windowQuotientEquiv hab) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) hM n

/-- The map `H^n[a, b) ⟶ H^n[a, c)`, for `b ≤ c`, induced by the inclusion of the window `[a, b)`
into the window `[a, c)` as its generators of action `< b`, natural in the index. -/
noncomputable def windowι (hbc : b ≤ c) (n : ℤ) :
    (hS.window a b).homologyFunctor hM n ⟶ (hS.window a c).homologyFunctor hM n :=
  (hS.windowSubIso hM hbc n).inv ≫
    ((hS.window_isActionNonincreasing a c).sublevel b).homologyι hM n

/-- The map `H^n[a, c) ⟶ H^n[b, c)`, for `a ≤ b`, induced by the projection of the window
`[a, c)` onto its generators of action `≥ b`, the window `[b, c)`, natural in the index. -/
noncomputable def windowπ (hab : a ≤ b) (n : ℤ) :
    (hS.window a c).homologyFunctor hM n ⟶ (hS.window b c).homologyFunctor hM n :=
  ((hS.window_isActionNonincreasing a c).sublevel b).homologyπ hM n ≫
    (hS.windowQuotientIso hM hab n).hom

/-- The connecting morphism `H^n[b, c) ⟶ H^m[a, b)`, for `a ≤ b ≤ c` and `n + 1 = m`, of the
long exact sequence of the triple, natural in the index. -/
noncomputable def windowδ (hab : a ≤ b) (hbc : b ≤ c) (n m : ℤ) (hnm : n + 1 = m) :
    (hS.window b c).homologyFunctor hM n ⟶ (hS.window a b).homologyFunctor hM m :=
  (hS.windowQuotientIso hM hab n).inv ≫
    ((hS.window_isActionNonincreasing a c).sublevel b).homologyδ hM n m hnm ≫
      (hS.windowSubIso hM hbc m).hom

variable (hab : a ≤ b) (hbc : b ≤ c)

@[reassoc (attr := simp)]
theorem windowι_comp_windowπ (n : ℤ) : hS.windowι hM hbc n ≫ hS.windowπ hM hab n = 0 := by
  simp [windowι, windowπ]

@[reassoc (attr := simp)]
theorem windowπ_comp_windowδ (n m : ℤ) (hnm : n + 1 = m) :
    hS.windowπ hM hab n ≫ hS.windowδ hM hab hbc n m hnm = 0 := by
  simp [windowπ, windowδ]

@[reassoc (attr := simp)]
theorem windowδ_comp_windowι (n m : ℤ) (hnm : n + 1 = m) :
    hS.windowδ hM hab hbc n m hnm ≫ hS.windowι hM hbc m = 0 := by
  simp [windowι, windowδ]

/-- **Exactness at the middle window**: `H^n[a, b) ⟶ H^n[a, c) ⟶ H^n[b, c)` is exact, as a
sequence of functors on `ι`. -/
theorem exact_windowι_windowπ (n : ℤ) :
    (ShortComplex.mk _ _ (hS.windowι_comp_windowπ hM hab hbc n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (((hS.window_isActionNonincreasing a c).sublevel b).exact_homologyι_homologyπ hM n)
  exact ShortComplex.isoMk (hS.windowSubIso hM hbc n) (Iso.refl _) (hS.windowQuotientIso hM hab n)
    (by simp [windowι]) (by simp [windowπ])

/-- **Exactness at the upper window**: `H^n[a, c) ⟶ H^n[b, c) ⟶ H^m[a, b)`, for `n + 1 = m`, is
exact, as a sequence of functors on `ι`. -/
theorem exact_windowπ_windowδ (n m : ℤ) (hnm : n + 1 = m) :
    (ShortComplex.mk _ _ (hS.windowπ_comp_windowδ hM hab hbc n m hnm)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (((hS.window_isActionNonincreasing a c).sublevel b).exact_homologyπ_homologyδ hM n m hnm)
  exact ShortComplex.isoMk (Iso.refl _) (hS.windowQuotientIso hM hab n) (hS.windowSubIso hM hbc m)
    (by simp [windowπ]) (by simp [windowδ])

/-- **Exactness at the lower window**: `H^n[b, c) ⟶ H^m[a, b) ⟶ H^m[a, c)`, for `n + 1 = m`, is
exact, as a sequence of functors on `ι`. -/
theorem exact_windowδ_windowι (n m : ℤ) (hnm : n + 1 = m) :
    (ShortComplex.mk _ _ (hS.windowδ_comp_windowι hM hab hbc n m hnm)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (((hS.window_isActionNonincreasing a c).sublevel b).exact_homologyδ_homologyι hM n m hnm)
  exact ShortComplex.isoMk (hS.windowQuotientIso hM hab n) (hS.windowSubIso hM hbc m) (Iso.refl _)
    (by simp [windowδ]) (by simp [windowι])

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- **The long exact sequence of a triple is exact at the middle window in the direct limit**:
when colimits of shape `ι` are exact, `lim H^n[a, b) ⟶ lim H^n[a, c) ⟶ lim H^n[b, c)` is
exact. -/
theorem exact_map_colim_windowι_windowπ (n : ℤ) :
    ((ShortComplex.mk _ _ (hS.windowι_comp_windowπ hM hab hbc n)).map colim).Exact :=
  (hS.exact_windowι_windowπ hM hab hbc n).map colim

/-- **The long exact sequence of a triple is exact at the upper window in the direct limit**:
when colimits of shape `ι` are exact, `lim H^n[a, c) ⟶ lim H^n[b, c) ⟶ lim H^m[a, b)`, for
`n + 1 = m`, is exact. -/
theorem exact_map_colim_windowπ_windowδ (n m : ℤ) (hnm : n + 1 = m) :
    ((ShortComplex.mk _ _ (hS.windowπ_comp_windowδ hM hab hbc n m hnm)).map colim).Exact :=
  (hS.exact_windowπ_windowδ hM hab hbc n m hnm).map colim

/-- **The long exact sequence of a triple is exact at the lower window in the direct limit**:
when colimits of shape `ι` are exact, `lim H^n[b, c) ⟶ lim H^m[a, b) ⟶ lim H^m[a, c)`, for
`n + 1 = m`, is exact. -/
theorem exact_map_colim_windowδ_windowι (n m : ℤ) (hnm : n + 1 = m) :
    ((ShortComplex.mk _ _ (hS.windowδ_comp_windowι hM hab hbc n m hnm)).map colim).Exact :=
  (hS.exact_windowδ_windowι hM hab hbc n m hnm).map colim

end Triple

end IsActionNonincreasing

end ContinuationSystem

end TauCeti
