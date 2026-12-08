/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Hom
public import TauCeti.Algebra.Homology.DG.Twisted.Invertible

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
`[a, b)`, the generators of action at least `a` and below `b`, is a continuation system
(`TauCeti.ContinuationSystem.IsActionNonincreasing.window`): the sublevel `b` of the quotient
system of the sublevel `a`. In symplectic homology, the windows `(−ε, ε)` and `(ε, ∞)` for `ε`
below every Reeb period define the zero-energy part and the positive part, which the source's
Propositions 3.44 and 3.45 compare.

For `a ≤ b ≤ c` the window `[a, b)` is a subsystem of the window `[a, c)`, with quotient the window
`[b, c)`. The generators of these systems are subtypes of subtypes, so the identification goes
through bijections of the generators: a family of bijections `e i : S.P i ≃ S'.P i` carrying the
gradings, the twisting cocycles and the continuation cocycles of `S` to those of `S'` is a
morphism of continuation systems (`TauCeti.ContinuationSystem.homOfEquiv`) which induces
isomorphisms of cohomology functors (`TauCeti.ContinuationSystem.homologyIsoOfEquiv`). The result
is the **long exact sequence of the triple** `a ≤ b ≤ c`,
`H^n[a, b) ⟶ H^n[a, c) ⟶ H^n[b, c) ⟶ H^(n+1)[a, b)`, as a sequence of functors on `ι`
(`TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowι_windowπ`,
`TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowπ_windowδ`,
`TauCeti.ContinuationSystem.IsActionNonincreasing.exact_windowδ_windowι`), and in the direct limit
when colimits of shape `ι` are exact (`exact_map_colim_windowι_windowπ` and its two companions).

When the direct limit of the whole system vanishes in two consecutive degrees, the connecting
morphism of a subsystem is an isomorphism in the direct limit
(`TauCeti.ContinuationSystem.Subsystem.isIso_colimMap_homologyδ`). This is how the vanishing of the
symplectic homology of the ball identifies its positive part with the zero-energy part shifted by
one degree.

## Main definitions

* `TauCeti.ContinuationSystem.homOfEquiv`: the morphism of continuation systems of a family of
  bijections of the generators preserving all the data.
* `TauCeti.ContinuationSystem.homologyIsoOfEquiv`: the isomorphism of cohomology functors it
  induces.
* `TauCeti.ContinuationSystem.IsActionNonincreasing.window`: the continuation system of the
  generators of action in `[a, b)`.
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
  exact in the direct limit.
* `TauCeti.ContinuationSystem.Subsystem.isIso_colimMap_homologyδ`: if the direct limit of the
  whole system vanishes in degrees `n` and `n + 1`, the connecting morphism of a subsystem is an
  isomorphism in the direct limit.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, Propositions 3.44 and 3.45.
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

/-! ### Bijections of the generators -/

section Equiv

/-- The permutation matrices of a bijection and of its inverse are mutually inverse. -/
private theorem ofEquiv_comp_ofEquiv_symm {P Q : Type uP} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] {ind : P → ℤ} {indQ : Q → ℤ} {mP : TwistingCocycle 𝒜 d P ind}
    {mQ : TwistingCocycle 𝒜 d Q indQ} (e : P ≃ Q) (hind : ∀ x, indQ (e x) = ind x)
    (hind' : ∀ y, ind (e.symm y) = indQ y) (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y)
    (hm' : ∀ x y, mP.m (e.symm x) (e.symm y) = mQ.m x y) :
    (ContinuationCocycle.ofEquiv h.map_one_eq_zero e hind hm).comp h
        (ContinuationCocycle.ofEquiv h.map_one_eq_zero e.symm hind' hm') =
      ContinuationCocycle.refl h.map_one_eq_zero mP := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]

variable {S S' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι} (e : ∀ i, S.P i ≃ S'.P i)
  (hind : ∀ i x, S'.ind i (e i x) = S.ind i x)
  (hm : ∀ i x y, (S'.m i).m (e i x) (e i y) = (S.m i).m x y)
  (hν : ∀ ⦃i j : ι⦄ (hij : i ≤ j) x y, (S'.ν hij).ν (e i x) (e j y) = (S.ν hij).ν x y)
include hν

/-- The permutation matrices of bijections `e i` and `e j` intertwine continuation cocycles whose
entries correspond under them. -/
private theorem comp_ofEquiv_eq {i j : ι} (hij : i ≤ j) :
    (S.ν hij).comp h (ContinuationCocycle.ofEquiv h.map_one_eq_zero (e j) (hind j) (hm j)) =
      (ContinuationCocycle.ofEquiv h.map_one_eq_zero (e i) (hind i) (hm i)).comp h
        (S'.ν hij) := by
  ext x y
  obtain ⟨y, rfl⟩ := (e j).surjective y
  simp [Matrix.mul_apply, hν hij]

/-- The **morphism of continuation systems of a bijection of the generators**: if bijections
`e i : S.P i ≃ S'.P i` carry the gradings, the twisting cocycles and the continuation cocycles of
`S` to those of `S'`, their permutation matrices form a morphism `S ⟶ S'`. -/
def homOfEquiv : S ⟶ S' where
  σ i := ContinuationCocycle.ofEquiv h.map_one_eq_zero (e i) (hind i) (hm i)
  nonempty_comm _ _ hij := ⟨ParametrizedCocycle.ofEq (comp_ofEquiv_eq e hind hm hν hij)⟩

@[simp]
theorem homOfEquiv_σ (i : ι) :
    (homOfEquiv e hind hm hν).σ i =
      ContinuationCocycle.ofEquiv h.map_one_eq_zero (e i) (hind i) (hm i) :=
  (rfl)

/-- A bijection of the generators preserving all the data induces isomorphisms of cohomology
functors. -/
theorem isIso_homologyMap_homOfEquiv (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    IsIso (homologyMap (homOfEquiv e hind hm hν) hM n) := by
  have hind' : ∀ i y, S.ind i ((e i).symm y) = S'.ind i y := fun i y ↦ by
    rw [← hind, Equiv.apply_symm_apply]
  have hm' : ∀ i x y, (S.m i).m ((e i).symm x) ((e i).symm y) = (S'.m i).m x y := fun i x y ↦ by
    rw [← hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hν' : ∀ ⦃i j : ι⦄ (hij : i ≤ j) x y,
      (S.ν hij).ν ((e i).symm x) ((e j).symm y) = (S'.ν hij).ν x y := fun i j hij x y ↦ by
    rw [← hν, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine isIso_homologyMap _ (homOfEquiv (fun i ↦ (e i).symm) hind' hm' hν') (fun i ↦ ?_)
    (fun i ↦ ?_) hM n
  · exact ⟨ParametrizedCocycle.ofEq (ofEquiv_comp_ofEquiv_symm (e i) (hind i) (hind' i) (hm i)
      (hm' i))⟩
  · refine ⟨ParametrizedCocycle.ofEq ?_⟩
    simpa using ofEquiv_comp_ofEquiv_symm (h := h) (e i).symm (hind' i) (hind i) (hm' i) (hm i)

/-- The **isomorphism of cohomology functors of a bijection of the generators** preserving the
gradings, the twisting cocycles and the continuation cocycles. -/
noncomputable def homologyIsoOfEquiv (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    S.homologyFunctor hM n ≅ S'.homologyFunctor hM n :=
  haveI := isIso_homologyMap_homOfEquiv e hind hm hν hM n
  asIso (homologyMap (homOfEquiv e hind hm hν) hM n)

@[simp]
theorem homologyIsoOfEquiv_hom (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    (homologyIsoOfEquiv e hind hm hν hM n).hom = homologyMap (homOfEquiv e hind hm hν) hM n :=
  (rfl)

end Equiv

/-! ### Vanishing direct limits -/

namespace Subsystem

variable {S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι} (T : S.Subsystem)
  (hM : IsDGRightModule h ℳ dM) [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- **The connecting morphism is an isomorphism when the direct limit vanishes**: if the direct
limit of the cohomology of the whole system vanishes in degrees `n` and `m = n + 1`, the connecting
morphism `lim H^n(P i ∖ S i) ⟶ lim H^m(S i)` of a subsystem is an isomorphism. -/
theorem isIso_colimMap_homologyδ (n m : ℤ) (hnm : n + 1 = m)
    (hn : IsZero (colim.obj (S.homologyFunctor hM n)))
    (hm : IsZero (colim.obj (S.homologyFunctor hM m))) :
    IsIso (colimMap (T.homologyδ hM n m hnm)) := by
  have hmono := (T.exact_map_colim_homologyπ_homologyδ hM n m hnm).mono_g (hn.eq_of_src _ _)
  have hepi := (T.exact_map_colim_homologyδ_homologyι hM n m hnm).epi_f (hm.eq_of_tgt _ _)
  simp only [ShortComplex.map_g, ShortComplex.map_f, colim_map] at hmono hepi
  exact isIso_of_mono_of_epi _

end Subsystem

/-! ### Action windows -/

namespace IsActionNonincreasing

variable {Γ : Type*} [LinearOrder Γ] {S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}
  {act : ∀ i, S.P i → Γ} (hS : S.IsActionNonincreasing act)

/-- **The generators below an action level do not raise the action**: the continuation system of
the subcomplexes of the generators of action `< a` does not raise the restricted actions. -/
theorem sublevel_toSub (a : Γ) :
    (hS.sublevel a).toSub.IsActionNonincreasing fun i x ↦ act i (Subtype.val x) where
  m_eq_zero i x y hxy := (Subsystem.toSub_m_apply _ i x y).trans (hS.m_eq_zero i _ _ hxy)
  ν_eq_zero _ _ hij x y hxy :=
    (Subsystem.toSub_ν_apply _ hij x y).trans (hS.ν_eq_zero hij _ _ hxy)
  exists_refl i := by
    let T := hS.sublevel a
    obtain ⟨η, hη⟩ := hS.exists_refl i
    have hηT : ∀ x y, x ∈ T.carrier i → y ∉ T.carrier i → η.h x y = 0 := fun x y hx hy ↦ by
      simp only [T, sublevel_carrier, Set.mem_ofPred_eq, not_lt] at hx hy
      exact hη x y (hx.trans_le hy)
    -- Unfold the cocycles of the system of subcomplexes to the restrictions of those of `S`.
    change ∃ η : ParametrizedCocycle (ContinuationCocycle.refl h.map_one_eq_zero
      ((S.m i).restrict (T.carrier i) ((S.m i).mul_eq_zero_of_forall_eq_zero (T.m_eq_zero i))))
      ((S.ν (le_refl i)).restrictSubcomplex _ (T.m_eq_zero i) _ (T.m_eq_zero i)
        (T.ν_eq_zero (le_refl i))), ∀ x y : T.carrier i, act i x < act i y → η.h x y = 0
    rw [← ContinuationCocycle.restrictSubcomplex_refl h.map_one_eq_zero _ (T.m_eq_zero i)
      (T.refl_ν_eq_zero i)]
    exact ⟨η.restrictSubcomplex _ _ _ _ _ _ hηT, fun x y hxy ↦ by simpa using hη x y hxy⟩
  exists_comp i j k hij hjk := by
    let T := hS.sublevel a
    obtain ⟨η, hη⟩ := hS.exists_comp hij hjk
    have hηT : ∀ x y, x ∈ T.carrier i → y ∉ T.carrier k → η.h x y = 0 := fun x y hx hy ↦ by
      simp only [T, sublevel_carrier, Set.mem_ofPred_eq, not_lt] at hx hy
      exact hη x y (hx.trans_le hy)
    -- As above, unfold to the restrictions of the cocycles of `S`.
    change ∃ η : ParametrizedCocycle
      (((S.ν hij).restrictSubcomplex _ (T.m_eq_zero i) _ (T.m_eq_zero j) (T.ν_eq_zero hij)).comp h
        ((S.ν hjk).restrictSubcomplex _ (T.m_eq_zero j) _ (T.m_eq_zero k) (T.ν_eq_zero hjk)))
      ((S.ν (hij.trans hjk)).restrictSubcomplex _ (T.m_eq_zero i) _ (T.m_eq_zero k)
        (T.ν_eq_zero (hij.trans hjk))),
      ∀ (x : T.carrier i) (y : T.carrier k), act i x < act k y → η.h x y = 0
    rw [← ContinuationCocycle.restrictSubcomplex_comp h _ _ _ _ _ _ _ _ _ _
      (T.comp_ν_eq_zero hij hjk)]
    exact ⟨η.restrictSubcomplex _ _ _ _ _ _ hηT, fun x y hxy ↦ by simpa using hη x y hxy⟩

/-- **The generators above an action level do not raise the action**: the continuation system of
the quotient complexes of the generators of action `≥ a` does not raise the restricted actions. -/
theorem sublevel_toQuotient (a : Γ) :
    (hS.sublevel a).toQuotient.IsActionNonincreasing fun i x ↦ act i (Subtype.val x) where
  m_eq_zero i x y hxy := (Subsystem.toQuotient_m_apply _ i x y).trans (hS.m_eq_zero i _ _ hxy)
  ν_eq_zero _ _ hij x y hxy :=
    (Subsystem.toQuotient_ν_apply _ hij x y).trans (hS.ν_eq_zero hij _ _ hxy)
  exists_refl i := by
    let T := hS.sublevel a
    obtain ⟨η, hη⟩ := hS.exists_refl i
    have hηT : ∀ x y, x ∉ (T.carrier i)ᶜ → y ∈ (T.carrier i)ᶜ → η.h x y = 0 := fun x y hx hy ↦ by
      simp only [T, sublevel_carrier, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, not_le] at hx hy
      exact hη x y (hx.trans_le hy)
    -- Unfold the cocycles of the system of quotient complexes to the restrictions of those of `S`.
    change ∃ η : ParametrizedCocycle (ContinuationCocycle.refl h.map_one_eq_zero
      ((S.m i).restrict (T.carrier i)ᶜ
        ((S.m i).mul_eq_zero_of_forall_eq_zero' (T.compl_m_eq_zero i))))
      ((S.ν (le_refl i)).restrictQuotient _ (T.compl_m_eq_zero i) _ (T.compl_m_eq_zero i)
        (T.compl_ν_eq_zero (le_refl i))), ∀ x y : ↥(T.carrier i)ᶜ, act i x < act i y → η.h x y = 0
    rw [← ContinuationCocycle.restrictQuotient_refl h.map_one_eq_zero _ (T.compl_m_eq_zero i)
      (T.compl_refl_ν_eq_zero i)]
    exact ⟨η.restrictQuotient _ _ _ _ _ _ hηT, fun x y hxy ↦ by simpa using hη x y hxy⟩
  exists_comp i j k hij hjk := by
    let T := hS.sublevel a
    obtain ⟨η, hη⟩ := hS.exists_comp hij hjk
    have hηT : ∀ x y, x ∉ (T.carrier i)ᶜ → y ∈ (T.carrier k)ᶜ → η.h x y = 0 := fun x y hx hy ↦ by
      simp only [T, sublevel_carrier, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, not_le] at hx hy
      exact hη x y (hx.trans_le hy)
    -- As above, unfold to the restrictions of the cocycles of `S`.
    change ∃ η : ParametrizedCocycle
      (((S.ν hij).restrictQuotient _ (T.compl_m_eq_zero i) _ (T.compl_m_eq_zero j)
        (T.compl_ν_eq_zero hij)).comp h
        ((S.ν hjk).restrictQuotient _ (T.compl_m_eq_zero j) _ (T.compl_m_eq_zero k)
          (T.compl_ν_eq_zero hjk)))
      ((S.ν (hij.trans hjk)).restrictQuotient _ (T.compl_m_eq_zero i) _ (T.compl_m_eq_zero k)
        (T.compl_ν_eq_zero (hij.trans hjk))),
      ∀ (x : ↥(T.carrier i)ᶜ) (y : ↥(T.carrier k)ᶜ), act i x < act k y → η.h x y = 0
    rw [← ContinuationCocycle.restrictQuotient_comp h _ _ _ _ _ _ _ _ _ _
      (T.compl_comp_ν_eq_zero hij hjk)]
    exact ⟨η.restrictQuotient _ _ _ _ _ _ hηT, fun x y hxy ↦ by simpa using hη x y hxy⟩

/-- The **action window** `[a, b)`: the continuation system of the generators of action at least
`a` and below `b`, the sublevel `b` of the system of the generators of action `≥ a`. -/
@[expose]
def window (a b : Γ) : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι :=
  ((hS.sublevel_toQuotient a).sublevel b).toSub

/-- The entries of the twisting cocycles of an action window are those of the system. -/
theorem window_m_apply (a b : Γ) (i : ι) (x y : (hS.window a b).P i) :
    ((hS.window a b).m i).m x y =
      (S.m i).m (Subtype.val (Subtype.val x)) (Subtype.val (Subtype.val y)) :=
  (Subsystem.toSub_m_apply _ i x y).trans (Subsystem.toQuotient_m_apply _ i _ _)

/-- The entries of the continuation cocycles of an action window are those of the system. -/
theorem window_ν_apply (a b : Γ) {i j : ι} (hij : i ≤ j) (x : (hS.window a b).P i)
    (y : (hS.window a b).P j) :
    ((hS.window a b).ν hij).ν x y =
      (S.ν hij).ν (Subtype.val (Subtype.val x)) (Subtype.val (Subtype.val y)) :=
  (Subsystem.toSub_ν_apply _ hij x y).trans (Subsystem.toQuotient_ν_apply _ hij _ _)

/-- **The action window does not raise the action.** -/
theorem window_isActionNonincreasing (a b : Γ) :
    (hS.window a b).IsActionNonincreasing fun i x ↦ act i (Subtype.val (Subtype.val x)) :=
  (hS.sublevel_toQuotient a).sublevel_toSub b

/-! ### The long exact sequence of a triple of action levels -/

section Triple

variable {a b c : Γ}

/-- The generators of action `< b` of the window `[a, c)` are those of the window `[a, b)`, for
`b ≤ c`. -/
private def windowSubEquiv (hbc : b ≤ c) (i : ι) :
    ((hS.window_isActionNonincreasing a c).sublevel b).toSub.P i ≃ (hS.window a b).P i where
  toFun y := ⟨Subtype.val (Subtype.val y), by
    have hy := Subtype.property y
    simp only [sublevel_carrier, Set.mem_ofPred_eq] at hy ⊢
    exact hy⟩
  invFun z := ⟨⟨Subtype.val z, by
    have hz := Subtype.property z
    simp only [sublevel_carrier, Set.mem_ofPred_eq] at hz ⊢
    exact hz.trans_le hbc⟩, by
    have hz := Subtype.property z
    simp only [sublevel_carrier, Set.mem_ofPred_eq] at hz ⊢
    exact hz⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The generators of action `≥ b` of the window `[a, c)` are those of the window `[b, c)`, for
`a ≤ b`. -/
private def windowQuotientEquiv (hab : a ≤ b) (i : ι) :
    ((hS.window_isActionNonincreasing a c).sublevel b).toQuotient.P i ≃ (hS.window b c).P i where
  toFun y := ⟨⟨Subtype.val (Subtype.val (Subtype.val y)), by
    have hy := Subtype.property y
    simp only [sublevel_carrier, Set.mem_compl_iff, Set.mem_ofPred_eq] at hy ⊢
    exact hy⟩, by
    have hy := Subtype.property (Subtype.val y)
    simp only [sublevel_carrier, Set.mem_ofPred_eq] at hy ⊢
    exact hy⟩
  invFun z := ⟨⟨⟨Subtype.val (Subtype.val z), by
    have hz := Subtype.property (Subtype.val z)
    simp only [sublevel_carrier, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hz ⊢
    exact hab.trans hz⟩, by
    have hz := Subtype.property z
    simp only [sublevel_carrier, Set.mem_ofPred_eq] at hz ⊢
    exact hz⟩, by
    have hz := Subtype.property (Subtype.val z)
    simp only [sublevel_carrier, Set.mem_compl_iff, Set.mem_ofPred_eq] at hz ⊢
    exact hz⟩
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
    (fun i x y ↦ by rw [window_m_apply, Subsystem.toSub_m_apply, window_m_apply]; rfl)
    (fun i j hij x y ↦ by rw [window_ν_apply, Subsystem.toSub_ν_apply, window_ν_apply]; rfl) hM n

/-- The cohomology of the generators of action `≥ b` of the window `[a, c)` is that of the window
`[b, c)`. -/
private noncomputable def windowQuotientIso (hab : a ≤ b) (n : ℤ) :
    ((hS.window_isActionNonincreasing a c).sublevel b).toQuotient.homologyFunctor hM n ≅
      (hS.window b c).homologyFunctor hM n :=
  -- Both sides have the entries of `S` at the same underlying generators.
  homologyIsoOfEquiv (hS.windowQuotientEquiv hab) (fun _ _ ↦ rfl)
    (fun i x y ↦ by rw [window_m_apply, Subsystem.toQuotient_m_apply, window_m_apply]; rfl)
    (fun i j hij x y ↦ by
      rw [window_ν_apply, Subsystem.toQuotient_ν_apply, window_ν_apply]; rfl) hM n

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
