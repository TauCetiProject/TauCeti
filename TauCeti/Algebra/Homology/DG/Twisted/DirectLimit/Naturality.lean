/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Hom

/-!
# Naturality of the long exact sequence of a subsystem

A subsystem `T` of a continuation system `S` (`TauCeti.ContinuationSystem.Subsystem`) gives a long
exact sequence of cohomology functors
`H^n(T) ⟶ H^n(S) ⟶ H^n(S ∖ T) ⟶ H^(n+1)(T)`, which stays exact in the direct limit. In Floer
theory `T` is the part of action below a level, and in the limit this is the tautological long
exact sequence of symplectic homology between its low-action and high-action parts. This file shows
that the sequence is natural in morphisms of continuation systems
(`TauCeti.ContinuationSystem.Hom`), such as the morphism whose direct limit is the Viterbo transfer
of an exact embedding of Liouville domains.

A morphism `φ : S ⟶ S'` **maps** a subsystem `T` of `S` to a subsystem `T'` of `S'`
(`TauCeti.ContinuationSystem.Hom.MapsTo`) when its continuation cocycles never leave the
subcomplexes, and some choice of the parametrized cocycles making its squares commute never leaves
them either. Then `φ` restricts to morphisms between the systems of the subcomplexes and between
the systems of the quotient complexes (`TauCeti.ContinuationSystem.Hom.MapsTo.toSub`,
`TauCeti.ContinuationSystem.Hom.MapsTo.toQuotient`), and the maps these three morphisms induce on
cohomology commute with the inclusions, the projections and the connecting morphisms of the two
long exact sequences, as natural transformations of functors on the index preorder and on the
direct limits.

For action windows: if the actions of both systems are not raised by their differentials and
continuation cocycles (`TauCeti.ContinuationSystem.IsActionNonincreasing`), and `φ` does not raise
them either (`TauCeti.ContinuationSystem.Hom.IsActionNonincreasing`), then `φ` maps the action
sublevel subsystem at each level `a` to the action sublevel subsystem at `a`
(`TauCeti.ContinuationSystem.Hom.IsActionNonincreasing.mapsTo_sublevel`). The identity morphism and
the reindexing morphism along an inflationary map (`TauCeti.ContinuationSystem.toComap`) do not
raise the actions, so by `mapsTo_sublevel` the long exact sequence of action windows is compatible
with computing the direct limit along a cofinal sequence.

## Main definitions

* `TauCeti.ContinuationSystem.Hom.MapsTo`: a morphism of continuation systems mapping a subsystem
  into a subsystem.
* `TauCeti.ContinuationSystem.Hom.MapsTo.toSub`, `TauCeti.ContinuationSystem.Hom.MapsTo.toQuotient`:
  its restrictions to the subcomplexes and to the quotient complexes.
* `TauCeti.ContinuationSystem.Hom.IsActionNonincreasing`: a morphism which does not raise the
  actions.

## Main results

* `TauCeti.ContinuationSystem.Hom.MapsTo.homologyι_comp_homologyMap`,
  `TauCeti.ContinuationSystem.Hom.MapsTo.homologyMap_comp_homologyπ`,
  `TauCeti.ContinuationSystem.Hom.MapsTo.homologyδ_comp_homologyMap`: the long exact sequence of a
  subsystem is natural, as a sequence of functors on the index preorder.
* `TauCeti.ContinuationSystem.Hom.MapsTo.colimMap_homologyι_comp_colimMap_homologyMap`,
  `TauCeti.ContinuationSystem.Hom.MapsTo.colimMap_homologyMap_comp_colimMap_homologyπ`,
  `TauCeti.ContinuationSystem.Hom.MapsTo.colimMap_homologyδ_comp_colimMap_homologyMap`: so is its
  direct limit.
* `TauCeti.ContinuationSystem.Hom.IsActionNonincreasing.mapsTo_sublevel`: a morphism which does not
  raise the actions maps action sublevels to action sublevels.
* `TauCeti.ContinuationSystem.IsActionNonincreasing.isActionNonincreasing_toComap`: the reindexing
  morphism along an inflationary map does not raise the actions.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, Propositions 3.45 and 3.46.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3 and §7(7a), the tautological long exact sequence and the Viterbo transfer.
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
  {S S' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}

/-! ### Morphisms mapping a subsystem into a subsystem -/

/-- A morphism `φ : S ⟶ S'` of continuation systems **maps** a subsystem `T` of `S` into a
subsystem `T'` of `S'` when its continuation cocycles never leave the subcomplexes, and some choice
of the parametrized cocycles joining the two composites in each of its squares never leaves them
either. -/
structure Hom.MapsTo (φ : S ⟶ S') (T : S.Subsystem) (T' : S'.Subsystem) : Prop where
  /-- The continuation cocycles of the morphism never leave the subcomplexes. -/
  σ_eq_zero : ∀ i x y, x ∈ T.carrier i → y ∉ T'.carrier i → (φ.σ i).ν x y = 0
  /-- Some parametrized cocycle joining the composites of `ν hij` and `σ j` and of `σ i` and
  `ν' hij` never leaves the subcomplexes. -/
  exists_comm : ∀ ⦃i j : ι⦄ (hij : i ≤ j),
    ∃ η : ParametrizedCocycle ((S.ν hij).comp h (φ.σ j)) ((φ.σ i).comp h (S'.ν hij)),
      ∀ x y, x ∈ T.carrier i → y ∉ T'.carrier j → η.h x y = 0

/-- **The identity morphism maps every subsystem to itself.** -/
theorem Hom.mapsTo_id (T : S.Subsystem) : (𝟙 S : S ⟶ S).MapsTo T T where
  σ_eq_zero i := by
    rw [ContinuationSystem.id_σ]
    exact T.refl_ν_eq_zero i
  exists_comm _ _ hij := ⟨ParametrizedCocycle.ofEq (by
    rw [ContinuationSystem.id_σ, ContinuationSystem.id_σ, ContinuationCocycle.comp_refl,
      ContinuationCocycle.refl_comp]),
    fun _ _ _ _ ↦ by rw [ParametrizedCocycle.ofEq_h, Pi.zero_apply, Pi.zero_apply]⟩

namespace Hom.MapsTo

variable {φ : S ⟶ S'} {T : S.Subsystem} {T' : S'.Subsystem} (hφ : φ.MapsTo T T')
include hφ

/-- The continuation cocycles of the morphism never enter the complements of the subcomplexes
from outside. -/
theorem compl_σ_eq_zero (i : ι) :
    ∀ x y, x ∉ (T.carrier i)ᶜ → y ∈ (T'.carrier i)ᶜ → (φ.σ i).ν x y = 0 :=
  (φ.σ i).forall_eq_zero_of_compl (hφ.σ_eq_zero i) (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl

/-- The **restriction of the morphism to the subcomplexes**: the restrictions of its continuation
cocycles, a morphism between the continuation systems of the subcomplexes. -/
def toSub : T.toSub ⟶ T'.toSub where
  σ i := (φ.σ i).restrictSubcomplex (T.carrier i) (T.m_eq_zero i) (T'.carrier i) (T'.m_eq_zero i)
    (hφ.σ_eq_zero i)
  nonempty_comm i j hij := by
    obtain ⟨η, hη⟩ := hφ.exists_comm hij
    -- Restrict `η` to the subcomplexes, and identify the restrictions of the two composites with
    -- the composites of the restrictions.
    exact ⟨(ParametrizedCocycle.ofEq (ContinuationCocycle.restrictSubcomplex_comp h _ _ _
      (T.m_eq_zero i) _ (T.m_eq_zero j) _ (T'.m_eq_zero j) (T.ν_eq_zero hij) (hφ.σ_eq_zero j)
      (ContinuationCocycle.comp_ν_eq_zero_of_forall_eq_zero h _ _ (T.ν_eq_zero hij)
        (hφ.σ_eq_zero j)))).symm.trans <|
      (η.restrictSubcomplex _ _ _ _ _ _ hη).trans <|
        ParametrizedCocycle.ofEq (ContinuationCocycle.restrictSubcomplex_comp h _ _ _
          (T.m_eq_zero i) _ (T'.m_eq_zero i) _ (T'.m_eq_zero j) (hφ.σ_eq_zero i)
          (T'.ν_eq_zero hij)
          (ContinuationCocycle.comp_ν_eq_zero_of_forall_eq_zero h _ _ (hφ.σ_eq_zero i)
            (T'.ν_eq_zero hij)))⟩

@[simp]
theorem toSub_σ (i : ι) :
    hφ.toSub.σ i = (φ.σ i).restrictSubcomplex (T.carrier i) (T.m_eq_zero i) (T'.carrier i)
      (T'.m_eq_zero i) (hφ.σ_eq_zero i) :=
  (rfl)

/-- The **restriction of the morphism to the quotient complexes**: the restrictions of its
continuation cocycles to the complements of the subsystems, a morphism between the continuation
systems of the quotient complexes. -/
def toQuotient : T.toQuotient ⟶ T'.toQuotient where
  σ i := (φ.σ i).restrictQuotient (T.carrier i)ᶜ (T.compl_m_eq_zero i) (T'.carrier i)ᶜ
    (T'.compl_m_eq_zero i) (hφ.compl_σ_eq_zero i)
  nonempty_comm i j hij := by
    obtain ⟨η, hη⟩ := hφ.exists_comm hij
    -- As for `toSub`, on the complements: the composites never enter the complement at the
    -- target from outside the complement at the source, and neither does `η`.
    exact ⟨(ParametrizedCocycle.ofEq (ContinuationCocycle.restrictQuotient_comp h _ _ _
      (T.compl_m_eq_zero i) _ (T.compl_m_eq_zero j) _ (T'.compl_m_eq_zero j)
      (T.compl_ν_eq_zero hij) (hφ.compl_σ_eq_zero j)
      (apply_eq_zero_of_compl (ContinuationCocycle.comp_ν_eq_zero_of_forall_eq_zero h _ _
        (T.ν_eq_zero hij) (hφ.σ_eq_zero j)) (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl))).symm.trans <|
      (η.restrictQuotient _ _ _ _ _ _
        (apply_eq_zero_of_compl hη (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl)).trans <|
        ParametrizedCocycle.ofEq (ContinuationCocycle.restrictQuotient_comp h _ _ _
          (T.compl_m_eq_zero i) _ (T'.compl_m_eq_zero i) _ (T'.compl_m_eq_zero j)
          (hφ.compl_σ_eq_zero i) (T'.compl_ν_eq_zero hij)
          (apply_eq_zero_of_compl (ContinuationCocycle.comp_ν_eq_zero_of_forall_eq_zero h _ _
            (hφ.σ_eq_zero i) (T'.ν_eq_zero hij)) (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl))⟩

@[simp]
theorem toQuotient_σ (i : ι) :
    hφ.toQuotient.σ i = (φ.σ i).restrictQuotient (T.carrier i)ᶜ (T.compl_m_eq_zero i)
      (T'.carrier i)ᶜ (T'.compl_m_eq_zero i) (hφ.compl_σ_eq_zero i) :=
  (rfl)

/-! ### Naturality of the long exact sequence -/

variable (hM : IsDGRightModule h ℳ dM)

/-- **The inclusions of the subcomplexes are natural**: the maps induced by `φ` and by its
restriction to the subcomplexes commute with the maps induced by the inclusions. -/
@[reassoc]
theorem homologyι_comp_homologyMap (n : ℤ) :
    T.homologyι hM n ≫ homologyMap φ hM n = homologyMap hφ.toSub hM n ≫ T'.homologyι hM n := by
  ext i : 2
  have hn := congrArg (HomologicalComplex.homologyMap · n)
    (ContinuationCocycle.ofRestrict_continuationHom_comp h (φ.σ i) _ (T.m_eq_zero i) _
      (T'.m_eq_zero i) (hφ.σ_eq_zero i) hM)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hn
  rw [NatTrans.comp_app, NatTrans.comp_app, Subsystem.homologyι_app, Subsystem.homologyι_app,
    homologyMap_app, homologyMap_app, toSub_σ]
  exact hn

/-- **The projections onto the quotient complexes are natural**: the maps induced by `φ` and by
its restriction to the quotient complexes commute with the maps induced by the projections. -/
@[reassoc]
theorem homologyMap_comp_homologyπ (n : ℤ) :
    homologyMap φ hM n ≫ T'.homologyπ hM n = T.homologyπ hM n ≫ homologyMap hφ.toQuotient hM n := by
  ext i : 2
  have hn := congrArg (HomologicalComplex.homologyMap · n)
    (ContinuationCocycle.toRestrict_continuationHom_comp h (φ.σ i) hM _ (T.compl_m_eq_zero i) _
      (T'.compl_m_eq_zero i) (hφ.compl_σ_eq_zero i))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hn
  rw [NatTrans.comp_app, NatTrans.comp_app, Subsystem.homologyπ_app, Subsystem.homologyπ_app,
    homologyMap_app, homologyMap_app, toQuotient_σ]
  exact hn.symm

/-- **The connecting morphisms are natural**: the maps induced by the restrictions of `φ` to the
quotient complexes and to the subcomplexes commute with the connecting morphisms
`H^n(S ∖ T) ⟶ H^m(T)`, for `n + 1 = m`. -/
@[reassoc]
theorem homologyδ_comp_homologyMap (n m : ℤ) (hnm : n + 1 = m) :
    T.homologyδ hM n m hnm ≫ homologyMap hφ.toSub hM m =
      homologyMap hφ.toQuotient hM n ≫ T'.homologyδ hM n m hnm := by
  ext i : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Subsystem.homologyδ_app, Subsystem.homologyδ_app,
    homologyMap_app, homologyMap_app, toSub_σ, toQuotient_σ]
  exact (φ.σ i).restrictShortComplexMap_δ h hM _ _ _ _ _ _ _ _ (hφ.σ_eq_zero i) n m hnm

/-! ### Naturality in the direct limit -/

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- **The inclusions of the subcomplexes are natural in the direct limit.** -/
@[reassoc]
theorem colimMap_homologyι_comp_colimMap_homologyMap (n : ℤ) :
    colimMap (T.homologyι hM n) ≫ colimMap (homologyMap φ hM n) =
      colimMap (homologyMap hφ.toSub hM n) ≫ colimMap (T'.homologyι hM n) := by
  simp only [colimMap_eq, ← Functor.map_comp, hφ.homologyι_comp_homologyMap hM n]

/-- **The projections onto the quotient complexes are natural in the direct limit.** -/
@[reassoc]
theorem colimMap_homologyMap_comp_colimMap_homologyπ (n : ℤ) :
    colimMap (homologyMap φ hM n) ≫ colimMap (T'.homologyπ hM n) =
      colimMap (T.homologyπ hM n) ≫ colimMap (homologyMap hφ.toQuotient hM n) := by
  simp only [colimMap_eq, ← Functor.map_comp, hφ.homologyMap_comp_homologyπ hM n]

/-- **The connecting morphisms are natural in the direct limit.** -/
@[reassoc]
theorem colimMap_homologyδ_comp_colimMap_homologyMap (n m : ℤ) (hnm : n + 1 = m) :
    colimMap (T.homologyδ hM n m hnm) ≫ colimMap (homologyMap hφ.toSub hM m) =
      colimMap (homologyMap hφ.toQuotient hM n) ≫ colimMap (T'.homologyδ hM n m hnm) := by
  simp only [colimMap_eq, ← Functor.map_comp, hφ.homologyδ_comp_homologyMap hM n m hnm]

end Hom.MapsTo

/-! ### Action windows -/

variable {Γ : Type*} [LinearOrder Γ]

/-- A morphism `φ : S ⟶ S'` of continuation systems **does not raise the actions**
`act i : S.P i → Γ` and `act' i : S'.P i → Γ` when the entries of its continuation cocycles, and
of some choice of the parametrized cocycles joining the two composites in each of its squares,
vanish from `x` to `y` whenever `act x < act' y`. In Floer theory these are the continuation maps
of monotone homotopies of Hamiltonians. -/
structure Hom.IsActionNonincreasing (φ : S ⟶ S') (act : ∀ i, S.P i → Γ)
    (act' : ∀ i, S'.P i → Γ) : Prop where
  /-- The continuation cocycles of the morphism do not raise the action. -/
  σ_eq_zero : ∀ i x y, act i x < act' i y → (φ.σ i).ν x y = 0
  /-- Some parametrized cocycle joining the composites of `ν hij` and `σ j` and of `σ i` and
  `ν' hij` does not raise the action. -/
  exists_comm : ∀ ⦃i j : ι⦄ (hij : i ≤ j),
    ∃ η : ParametrizedCocycle ((S.ν hij).comp h (φ.σ j)) ((φ.σ i).comp h (S'.ν hij)),
      ∀ x y, act i x < act' j y → η.h x y = 0

/-- **A morphism which does not raise the actions maps action sublevels to action sublevels**: it
maps the generators of action `< a` of `S` into those of `S'`, throughout the systems. -/
theorem Hom.IsActionNonincreasing.mapsTo_sublevel {φ : S ⟶ S'} {act : ∀ i, S.P i → Γ}
    {act' : ∀ i, S'.P i → Γ} (hφ : φ.IsActionNonincreasing act act')
    (hS : S.IsActionNonincreasing act) (hS' : S'.IsActionNonincreasing act') (a : Γ) :
    φ.MapsTo (hS.sublevel a) (hS'.sublevel a) where
  σ_eq_zero i x y hx hy := by
    rw [IsActionNonincreasing.sublevel_carrier, Set.mem_ofPred_eq] at hx
    rw [IsActionNonincreasing.sublevel_carrier, Set.mem_ofPred_eq, not_lt] at hy
    exact hφ.σ_eq_zero i x y (hx.trans_le hy)
  exists_comm i j hij := (hφ.exists_comm hij).imp fun _ hη x y hx hy ↦ by
    rw [IsActionNonincreasing.sublevel_carrier, Set.mem_ofPred_eq] at hx
    rw [IsActionNonincreasing.sublevel_carrier, Set.mem_ofPred_eq, not_lt] at hy
    exact hη x y (hx.trans_le hy)

/-- **The identity morphism does not raise the actions.** -/
theorem Hom.isActionNonincreasing_id (act : ∀ i, S.P i → Γ) :
    (𝟙 S : S ⟶ S).IsActionNonincreasing act act where
  σ_eq_zero i x y hxy := by
    rw [ContinuationSystem.id_σ, ContinuationCocycle.refl_ν,
      Matrix.one_apply_ne fun hxy' ↦ (hxy' ▸ hxy).false]
  exists_comm _ _ hij := ⟨ParametrizedCocycle.ofEq (by
    rw [ContinuationSystem.id_σ, ContinuationSystem.id_σ, ContinuationCocycle.comp_refl,
      ContinuationCocycle.refl_comp]),
    fun _ _ _ ↦ by rw [ParametrizedCocycle.ofEq_h, Pi.zero_apply, Pi.zero_apply]⟩

omit [GradedAlgebra 𝒜] in
/-- Two parametrized cocycles into a common continuation cocycle `ν`, from cocycles equal to `ν₀`
and to `ν₁`, give a parametrized cocycle from `ν₀` to `ν₁` whose entries vanish wherever both of
theirs do. The equations let the endpoints differ from those of the given cocycles up to
definitional unfolding, as for the continuation cocycles of `toComap` and `comap`. -/
private theorem exists_parametrizedCocycle_of_eq {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ}
    [Fintype P] [Fintype Q] {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
    {ν₀ ν₁ ν₀' ν₁' ν : ContinuationCocycle mP mQ} {p : P → Q → Prop} (e₀ : ν₀ = ν₀')
    (e₁ : ν₁ = ν₁') (η₁ : ParametrizedCocycle ν₀' ν) (η₂ : ParametrizedCocycle ν₁' ν)
    (hη₁ : ∀ x y, p x y → η₁.h x y = 0) (hη₂ : ∀ x y, p x y → η₂.h x y = 0) :
    ∃ η : ParametrizedCocycle ν₀ ν₁, ∀ x y, p x y → η.h x y = 0 := by
  subst e₀ e₁
  refine ⟨η₁.trans η₂.symm, fun x y hxy ↦ ?_⟩
  rw [ParametrizedCocycle.trans_h, ParametrizedCocycle.symm_h, Pi.add_apply, Pi.add_apply,
    Pi.neg_apply, Pi.neg_apply, hη₁ x y hxy, hη₂ x y hxy, neg_zero, add_zero]

namespace IsActionNonincreasing

variable {act : ∀ i, S.P i → Γ} (hS : S.IsActionNonincreasing act)
include hS

/-- **Restriction along a monotone map keeps the actions non-increasing**: the actions
`act (f i)` on the restriction of `S` along `f` are not raised. -/
theorem comap {ι' : Type w} [Preorder ι'] (f : ι' →o ι) :
    (S.comap f).IsActionNonincreasing fun i ↦ act (f i) where
  m_eq_zero i := hS.m_eq_zero (f i)
  ν_eq_zero _ _ hij := hS.ν_eq_zero (f.monotone hij)
  exists_refl i := hS.exists_refl (f i)
  exists_comp _ _ _ hij hjk := hS.exists_comp (f.monotone hij) (f.monotone hjk)

/-- **The reindexing morphism does not raise the actions**: for an inflationary monotone map `f`,
the continuation cocycles `ν (i ≤ f i)` from `S` to its restriction along `f` do not raise the
actions `act i` and `act (f i)`. -/
theorem isActionNonincreasing_toComap (f : ι →o ι) (hf : ∀ i, i ≤ f i) :
    (S.toComap f hf).IsActionNonincreasing act fun i ↦ act (f i) where
  σ_eq_zero i := by
    rw [toComap_σ]
    exact hS.ν_eq_zero (hf i)
  exists_comm i j hij := by
    -- The two composites are joined through `ν (i ≤ f j)`, as in `toComap`.
    obtain ⟨η₁, hη₁⟩ := hS.exists_comp hij (hf j)
    obtain ⟨η₂, hη₂⟩ := hS.exists_comp (hf i) (f.monotone hij)
    exact exists_parametrizedCocycle_of_eq (congrArg ((S.ν hij).comp h) (toComap_σ S f hf j))
      (by rw [toComap_σ, comap_ν]; rfl) η₁ η₂ hη₁ hη₂

end IsActionNonincreasing

end ContinuationSystem

end TauCeti
