/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import TauCeti.Topology.Sheaves.Stalks
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# Linear maps from stalks of presheaves of modules

Mathlib endows the stalk of a presheaf of modules with a module structure over the stalk of
its ring presheaf, without requiring commutativity. This file gives its linear universal property:
compatible additive maps on sections that respect scalar multiplication by germs induce a linear
map from the stalk. Over commutative coefficients, `germSemilinear` bundles the germ map of
sections as a map semilinear along the ring germ map, and `stalkMapCommRing` is the stalk map of a
morphism, linear over the commutative-ring stalk. As a function it is the stalk map of the
underlying morphism of abelian presheaves (`coe_stalkMapCommRing`). It is functorial, so an
isomorphism induces the linear stalk equivalence `stalkLinearEquivCommRing`. The stalk of the
unit presheaf of modules is the ring stalk (`unitStalkLinearEquivCommRing`).

Relations between germs spread out: finitely many germs in the image of a stalk map lift to
sections over a neighbourhood (`exists_forall_stalkMapCommRing_germ_eq`), and finitely many germs in
the span of the germs of given sections are linear combinations of them over a neighbourhood
(`exists_forall_germ_eq_linearCombination`).

It also constructs the stalk map of a morphism defined on a neighborhood, for use with
local morphisms such as sections of an internal Hom.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace PresheafOfModules

variable {X : TopCat.{u}} {R : X.Presheaf RingCat.{u}}
  (M : PresheafOfModules.{u} R) (x : X)
  {T : Type u} [AddCommGroup T]

variable [Module (R.stalk x) T]

/-- Compatible section maps that are linear for the ring germ maps induce a linear map from
the module stalk. -/
def stalkLift
    (f : ∀ (U : Opens X), x ∈ U → M.obj (op U) →+ T)
    (hf : ∀ {U V : Opens X} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)),
      f U hx (M.map i.op m) = f V (i.le hx) m)
    (hs : ∀ (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) (m : M.obj (op U)),
      f U hx (r • m) = R.germ U x hx r • f U hx m) :
    ↑(TopCat.Presheaf.stalk M.presheaf x) →ₗ[R.stalk x] T where
  toFun := TopCat.Presheaf.stalkLiftAddHom M.presheaf x f hf
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, r, rfl⟩ := R.exists_germ_eq r
    obtain ⟨V, hVU, hxV, m, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf m hxU
    rw [← R.germ_res_apply (homOfLE hVU) x hxV r,
      ← M.germ_ringCat_smul (R := R) x V hxV (R.map (homOfLE hVU).op r) m]
    exact (TopCat.Presheaf.stalkLiftAddHom_germ M.presheaf x f hf V hxV _).trans
      ((hs V hxV (R.map (homOfLE hVU).op r) m).trans
        (congrArg (fun t : T ↦ R.germ V x hxV (R.map (homOfLE hVU).op r) • t)
          (TopCat.Presheaf.stalkLiftAddHom_germ M.presheaf x f hf V hxV m).symm))

/-- The linear map induced from compatible section maps takes a germ to its prescribed value. -/
theorem stalkLift_germ
    (f : ∀ (U : Opens X), x ∈ U → M.obj (op U) →+ T)
    (hf : ∀ {U V : Opens X} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)),
      f U hx (M.map i.op m) = f V (i.le hx) m)
    (hs : ∀ (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) (m : M.obj (op U)),
      f U hx (r • m) = R.germ U x hx r • f U hx m)
    (U : Opens X) (hx : x ∈ U) (m : M.obj (op U)) :
    M.stalkLift x f hf hs (TopCat.Presheaf.germ M.presheaf U x hx m) = f U hx m :=
  TopCat.Presheaf.stalkLiftAddHom_germ M.presheaf x f hf U hx m

section CommRing

variable {S : X.Presheaf CommRingCat.{u}}
  (N : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat.{u}))
  [Module (S.stalk x) T]

/-- Compatible section maps linear for the original commutative-ring germs induce a linear
map from the module stalk. This retains the commutative-ring stalk carrier, which differs
from the stalk of the presheaf obtained by forgetting commutativity. -/
def stalkLiftCommRing
    (f : ∀ (U : Opens X), x ∈ U → N.obj (op U) →+ T)
    (hf : ∀ {U V : Opens X} (i : U ⟶ V) (hx : x ∈ U) (m : N.obj (op V)),
      f U hx (N.map i.op m) = f V (i.le hx) m)
    (hs : ∀ (U : Opens X) (hx : x ∈ U) (r : S.obj (op U)) (m : N.obj (op U)),
      f U hx (r • m) = S.germ U x hx r • f U hx m) :
    ↑(TopCat.Presheaf.stalk N.presheaf x) →ₗ[S.stalk x] T where
  toFun := TopCat.Presheaf.stalkLiftAddHom N.presheaf x f hf
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, r, rfl⟩ := S.exists_germ_eq r
    obtain ⟨V, hVU, hxV, m, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq N.presheaf m hxU
    rw [← S.germ_res_apply (homOfLE hVU) x hxV r,
      ← N.germ_smul (R := S) x V hxV (S.map (homOfLE hVU).op r) m]
    exact (TopCat.Presheaf.stalkLiftAddHom_germ N.presheaf x f hf V hxV _).trans
      ((hs V hxV (S.map (homOfLE hVU).op r) m).trans
        (congrArg (fun t : T ↦ S.germ V x hxV (S.map (homOfLE hVU).op r) • t)
          (TopCat.Presheaf.stalkLiftAddHom_germ N.presheaf x f hf V hxV m).symm))

/-- The commutative-ring linear stalk lift takes a germ to its prescribed value. -/
theorem stalkLiftCommRing_germ
    (f : ∀ (U : Opens X), x ∈ U → N.obj (op U) →+ T)
    (hf : ∀ {U V : Opens X} (i : U ⟶ V) (hx : x ∈ U) (m : N.obj (op V)),
      f U hx (N.map i.op m) = f V (i.le hx) m)
    (hs : ∀ (U : Opens X) (hx : x ∈ U) (r : S.obj (op U)) (m : N.obj (op U)),
      f U hx (r • m) = S.germ U x hx r • f U hx m)
    (U : Opens X) (hx : x ∈ U) (m : N.obj (op U)) :
    N.stalkLiftCommRing x f hf hs (TopCat.Presheaf.germ N.presheaf U x hx m) = f U hx m :=
  TopCat.Presheaf.stalkLiftAddHom_germ N.presheaf x f hf U hx m

/-- The germ map of a presheaf of modules over a presheaf of commutative rings, as a map
semilinear along the ring germ map. -/
def germSemilinear (U : Opens X) (hx : x ∈ U) :
    N.obj (op U) →ₛₗ[(S.germ U x hx).hom] ↑(TopCat.Presheaf.stalk N.presheaf x) where
  toFun := TopCat.Presheaf.germ N.presheaf U x hx
  map_add' := map_add _
  map_smul' r m := N.germ_smul x U hx r m

/-- The semilinear germ map is the germ map. -/
@[simp]
theorem germSemilinear_apply (U : Opens X) (hx : x ∈ U) (m : N.obj (op U)) :
    N.germSemilinear x U hx m = TopCat.Presheaf.germ N.presheaf U x hx m :=
  (rfl)

variable {N} {N' : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat.{u})}

private def stalkMapCommRingSection (f : N ⟶ N') (U : Opens X) (hx : x ∈ U) :
    N.obj (op U) →+ ↑(TopCat.Presheaf.stalk N'.presheaf x) :=
  (N'.germSemilinear x U hx).toAddMonoidHom.comp (f.app (op U)).hom.toAddMonoidHom

private theorem stalkMapCommRingSection_res (f : N ⟶ N') {U V : Opens X} (i : U ⟶ V)
    (hx : x ∈ U) (m : N.obj (op V)) :
    stalkMapCommRingSection x f U hx (N.map i.op m) =
      stalkMapCommRingSection x f V (i.le hx) m :=
  (congrArg (TopCat.Presheaf.germ N'.presheaf _ x hx) (naturality_apply f i.op m)).trans
    (TopCat.Presheaf.germ_res_apply N'.presheaf i x hx _)

private theorem stalkMapCommRingSection_smul (f : N ⟶ N') (U : Opens X) (hx : x ∈ U)
    (r : S.obj (op U)) (m : N.obj (op U)) :
    stalkMapCommRingSection x f U hx (r • m) =
      S.germ U x hx r • stalkMapCommRingSection x f U hx m :=
  (congrArg (TopCat.Presheaf.germ N'.presheaf U x hx) ((f.app (op U)).hom.map_smul r m)).trans
    (N'.germ_smul x U hx r _)

/-- A morphism of presheaves of modules over a presheaf of commutative rings induces a map on
stalks, linear over the commutative-ring stalk. -/
def stalkMapCommRing (f : N ⟶ N') :
    ↑(TopCat.Presheaf.stalk N.presheaf x) →ₗ[S.stalk x] ↑(TopCat.Presheaf.stalk N'.presheaf x) :=
  N.stalkLiftCommRing x (stalkMapCommRingSection x f)
    (stalkMapCommRingSection_res x f) (stalkMapCommRingSection_smul x f)

/-- The stalk map of a morphism sends a germ to the germ of its image. -/
@[simp]
theorem stalkMapCommRing_germ (f : N ⟶ N') (U : Opens X) (hx : x ∈ U) (m : N.obj (op U)) :
    dsimp% only [presheaf_obj_coe]
    (stalkMapCommRing x f (TopCat.Presheaf.germ N.presheaf U x hx m) =
      TopCat.Presheaf.germ N'.presheaf U x hx (f.app (op U) m)) :=
  N.stalkLiftCommRing_germ x (stalkMapCommRingSection x f)
    (stalkMapCommRingSection_res x f) (stalkMapCommRingSection_smul x f) U hx m

/-- The stalk map of the identity is the identity. -/
@[simp]
theorem stalkMapCommRing_id : stalkMapCommRing x (𝟙 N) = LinearMap.id := by
  ext t
  obtain ⟨U, hx, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  exact stalkMapCommRing_germ x (𝟙 N) U hx t

/-- The stalk map of a composite is the composite of the stalk maps. -/
theorem stalkMapCommRing_comp {N'' : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat.{u})}
    (f : N ⟶ N') (g : N' ⟶ N'') :
    stalkMapCommRing x (f ≫ g) = stalkMapCommRing x g ∘ₗ stalkMapCommRing x f := by
  ext t
  obtain ⟨U, hx, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  exact (stalkMapCommRing_germ x (f ≫ g) U hx t).trans
    ((stalkMapCommRing_germ x g U hx _).symm.trans
      (congrArg _ (stalkMapCommRing_germ x f U hx t).symm))

/-- An isomorphism of presheaves of modules over a presheaf of commutative rings induces a
linear equivalence of stalks over the commutative-ring stalk. -/
def stalkLinearEquivCommRing (e : N ≅ N') :
    ↑(TopCat.Presheaf.stalk N.presheaf x) ≃ₗ[S.stalk x] ↑(TopCat.Presheaf.stalk N'.presheaf x) :=
  LinearEquiv.ofLinearMap (stalkMapCommRing x e.hom) (stalkMapCommRing x e.inv)
    (by rw [← stalkMapCommRing_comp, e.inv_hom_id, stalkMapCommRing_id])
    (by rw [← stalkMapCommRing_comp, e.hom_inv_id, stalkMapCommRing_id])

/-- The stalk equivalence of an isomorphism is the stalk map of its forward morphism. -/
@[simp]
theorem stalkLinearEquivCommRing_apply (e : N ≅ N') (t : ↑(TopCat.Presheaf.stalk N.presheaf x)) :
    stalkLinearEquivCommRing x e t = stalkMapCommRing x e.hom t :=
  (rfl)

/-- The inverse of the stalk equivalence of an isomorphism is the stalk map of its inverse. -/
@[simp]
theorem stalkLinearEquivCommRing_symm_apply (e : N ≅ N')
    (t : ↑(TopCat.Presheaf.stalk N'.presheaf x)) :
    (stalkLinearEquivCommRing x e).symm t = stalkMapCommRing x e.inv t :=
  (rfl)

/-- As a function, the stalk map of a morphism of presheaves of modules is the stalk map of the
underlying morphism of presheaves of abelian groups. -/
theorem coe_stalkMapCommRing (f : N ⟶ N') :
    ⇑(stalkMapCommRing x f) =
      ⇑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((toPresheaf _).map f)) := by
  funext s
  obtain ⟨U, hx, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.presheaf s
  exact (stalkMapCommRing_germ x f U hx m).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ((toPresheaf _).map f) m).symm

/-- A linear stalk map over the commutative-ring stalk is bijective exactly when the stalk map
of the underlying presheaves of abelian groups is an isomorphism. -/
theorem bijective_stalkMapCommRing_iff_isIso (f : N ⟶ N') :
    Function.Bijective (stalkMapCommRing x f) ↔
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((toPresheaf _).map f)) := by
  rw [coe_stalkMapCommRing]
  exact (ConcreteCategory.isIso_iff_bijective _).symm

variable (N) in
/-- The germ of a linear combination of sections is the linear combination of their germs. The
sections may live over an open `U` larger than the open `V` carrying the coefficients. -/
theorem germ_sum_smul_map {ι : Type*} [Fintype ι] {U V : Opens X} (f : V ⟶ U) (hx : x ∈ V)
    (c : ι → S.obj (op V)) (s : ι → N.obj (op U)) :
    dsimp% only [presheaf_obj_coe]
    (TopCat.Presheaf.germ N.presheaf V x hx (∑ i, c i • N.map f.op (s i)) =
      Fintype.linearCombination ↑(S.stalk x)
        (fun i ↦ TopCat.Presheaf.germ N.presheaf U x (f.le hx) (s i))
        fun i ↦ S.germ V x hx (c i)) :=
  (map_sum (TopCat.Presheaf.germ N.presheaf V x hx).hom _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ (N.germ_smul x V hx (c i) _).trans
      (congrArg _ (TopCat.Presheaf.germ_res_apply N.presheaf f x hx (s i))))

/-- The germ of a combination of ring sections over an open `U`, with coefficients over a smaller
open `V`, is the combination of their germs: the analogue of `germ_sum_smul_map` for the presheaf of
rings itself. -/
theorem _root_.TopCat.Presheaf.germ_sum_mul_map {ι : Type*} [Fintype ι] {U V : Opens X}
    (f : V ⟶ U) (hx : x ∈ V) (c : ι → S.obj (op V)) (s : ι → S.obj (op U)) :
    S.germ V x hx (∑ i, c i * S.map f.op (s i)) =
      ∑ i, S.germ V x hx (c i) * S.germ U x (f.le hx) (s i) := by
  simp only [map_sum, map_mul, TopCat.Presheaf.germ_res_apply]

/-- If the germs at `x` of finitely many sections `t k` of `N'` are in the image of the stalk map
of `f : N ⟶ N'`, then near `x` the `t k` are, on germs, the images of sections of `N`. -/
theorem exists_forall_stalkMapCommRing_germ_eq (f : N ⟶ N') {κ : Type*} [Finite κ]
    {U : Opens X} (hx : x ∈ U) (t : κ → N'.obj (op U))
    (h : ∀ k, TopCat.Presheaf.germ N'.presheaf U x hx (t k) ∈
      LinearMap.range (stalkMapCommRing x f)) :
    ∃ (V : Opens X) (hVU : V ≤ U) (_ : x ∈ V) (s : κ → N.obj (op V)), ∀ y (hy : y ∈ V) k,
      stalkMapCommRing y f (TopCat.Presheaf.germ N.presheaf V y hy (s k)) =
        TopCat.Presheaf.germ N'.presheaf U y (hVU hy) (t k) := by
  choose z hz using h
  obtain ⟨V, _, hxV, s, hs⟩ := TopCat.Presheaf.exists_le_germ_eq_family N.presheaf z hx
  obtain ⟨W, hWV, hWU, hxW, hW⟩ := TopCat.Presheaf.exists_forall_germ_eq_family N'.presheaf hxV hx
    (fun k ↦ f.app (op V) (s k)) t fun k ↦ by
      rw [← hz k, ← hs k]
      exact (stalkMapCommRing_germ x f V hxV (s k)).symm
  refine ⟨W, hWU, hxW, fun k ↦ N.map (homOfLE hWV).op (s k), fun y hy k ↦ ?_⟩
  rw [← hW y hy k]
  exact (congrArg _ (TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE hWV) y hy (s k))).trans
    (stalkMapCommRing_germ y f V (hWV hy) (s k))

variable (N) in
/-- If the germs at `x` of finitely many sections `t k` lie in the span of the germs of the finitely
many sections `s i`, then near `x` the `t k` are, on germs, linear combinations of the `s i` with
coefficients in the sections of `S`. -/
theorem exists_forall_germ_eq_linearCombination {ι κ : Type*} [Fintype ι] [Finite κ]
    {U V : Opens X} (hxU : x ∈ U) (hxV : x ∈ V) (s : ι → N.obj (op U)) (t : κ → N.obj (op V))
    (h : ∀ k, TopCat.Presheaf.germ N.presheaf V x hxV (t k) ∈
      Submodule.span ↑(S.stalk x)
        (Set.range fun i ↦ TopCat.Presheaf.germ N.presheaf U x hxU (s i))) :
    ∃ (W : Opens X) (hWU : W ≤ U) (hWV : W ≤ V) (_ : x ∈ W) (a : κ → ι → S.obj (op W)),
      ∀ y (hy : y ∈ W) k, TopCat.Presheaf.germ N.presheaf V y (hWV hy) (t k) =
        Fintype.linearCombination ↑(S.stalk y)
          (fun i ↦ TopCat.Presheaf.germ N.presheaf U y (hWU hy) (s i))
          fun i ↦ S.germ W y hy (a k i) := by
  simp only [← Fintype.range_linearCombination, LinearMap.mem_range] at h
  choose c hc using h
  obtain ⟨W, hWU, hxW, a, ha⟩ := S.exists_le_germ_eq_family (fun p : κ × ι ↦ c p.1 p.2) hxU
  obtain ⟨W', hW', hW'V, hxW', H⟩ := TopCat.Presheaf.exists_forall_germ_eq_family N.presheaf hxW hxV
    (fun k ↦ ∑ i, a (k, i) • N.map (homOfLE hWU).op (s i)) t fun k ↦ by
      rw [← hc k]
      exact (N.germ_sum_smul_map x (homOfLE hWU) hxW _ s).trans
        (congrArg _ (funext fun i ↦ ha (k, i)))
  exact ⟨W', hW'.trans hWU, hW'V, hxW', fun k i ↦ S.map (homOfLE hW').op (a (k, i)),
    fun y hy k ↦ (H y hy k).symm.trans ((N.germ_sum_smul_map y (homOfLE hWU) (hW' hy) _ s).trans
      (congrArg _ (funext fun i ↦ (S.germ_res_apply (homOfLE hW') y hy _).symm)))⟩

variable (S)

/-- The comparison `unitStalkLinearEquivCommRing` as an isomorphism of abelian groups: the forgetful
functor from commutative rings to abelian groups preserves the filtered colimit defining a stalk. -/
private def unitStalkIso :
    AddCommGrpCat.of (S.stalk x) ≅
      TopCat.Presheaf.stalk (unit (S ⋙ forget₂ CommRingCat RingCat.{u})).presheaf x :=
  preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
    ((OpenNhds.inclusion x).op ⋙ S)

private theorem unitStalkIso_hom_germ (U : Opens X) (hx : x ∈ U) (r : S.obj (op U)) :
    (unitStalkIso x S).hom (S.germ U x hx r) =
      TopCat.Presheaf.germ (unit (S ⋙ forget₂ CommRingCat RingCat.{u})).presheaf U x hx r :=
  ConcreteCategory.congr_hom
    (ι_preservesColimitIso_hom (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((OpenNhds.inclusion x).op ⋙ S) (op (⟨U, hx⟩ : OpenNhds x))) r

/-- The stalk of a presheaf of commutative rings, regarded as a presheaf of modules over itself, is
the ring stalk. -/
def unitStalkLinearEquivCommRing :
    ↑(S.stalk x) ≃ₗ[S.stalk x]
      ↑(TopCat.Presheaf.stalk (unit (S ⋙ forget₂ CommRingCat RingCat.{u})).presheaf x) :=
  (unitStalkIso x S).addCommGroupIsoToAddEquiv.toLinearEquiv fun a m ↦ by
    obtain ⟨U, hxU, r, rfl⟩ := S.exists_germ_eq a
    obtain ⟨V, hVU, hxV, s, rfl⟩ := S.exists_le_germ_eq m hxU
    rw [← S.germ_res_apply (homOfLE hVU) x hxV r, smul_eq_mul, ← map_mul]
    refine (unitStalkIso_hom_germ x S V hxV _).trans ?_
    refine Eq.trans ?_ (congrArg _ (unitStalkIso_hom_germ x S V hxV s)).symm
    exact (unit (S ⋙ forget₂ CommRingCat RingCat.{u})).germ_smul x V hxV _ s

/-- The unit stalk equivalence sends a ring germ to the germ of the same section. -/
@[simp]
theorem unitStalkLinearEquivCommRing_germ (U : Opens X) (hx : x ∈ U) (r : S.obj (op U)) :
    unitStalkLinearEquivCommRing x S (S.germ U x hx r) =
      TopCat.Presheaf.germ (unit (S ⋙ forget₂ CommRingCat RingCat.{u})).presheaf U x hx r :=
  unitStalkIso_hom_germ x S U hx r

/-- The inverse unit stalk equivalence sends the germ of a section to its ring germ. -/
@[simp]
theorem unitStalkLinearEquivCommRing_symm_germ (U : Opens X) (hx : x ∈ U) (r : S.obj (op U)) :
    dsimp% only [presheaf_obj_coe, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((unitStalkLinearEquivCommRing x S).symm
      (TopCat.Presheaf.germ (unit (S ⋙ forget₂ CommRingCat RingCat.{u})).presheaf U x hx r) =
      S.germ U x hx r) :=
  (LinearEquiv.symm_apply_eq _).mpr (unitStalkLinearEquivCommRing_germ x S U hx r).symm

end CommRing

variable {N : PresheafOfModules.{u} R}

variable (U : Opens X)
  (φ : (pushforward₀ (Over.forget U) R).obj M ⟶
    (pushforward₀ (Over.forget U) R).obj N)

private def stalkMapOverSection (hxU : x ∈ U) :
    ∀ (V : Opens X), x ∈ V → M.obj (op V) →+ ↑(TopCat.Presheaf.stalk N.presheaf x) :=
  fun V hxV ↦ AddMonoidHom.mk'
      (fun m ↦ TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩
        (φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))
          (M.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op m)))
      (fun a b ↦ (congrArg (fun t ↦ TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩
        (φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U))) t))
          ((M.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op).hom.map_add a b)).trans
            ((congrArg (TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩)
              ((φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))).hom.map_add _ _)).trans
                ((TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩).hom.map_add _ _)))

private theorem stalkMapOverSection_res (hxU : x ∈ U) :
    ∀ {V W : Opens X} (i : V ⟶ W) (hxV : x ∈ V) (m : M.obj (op W)),
      stalkMapOverSection M x U φ hxU V hxV (M.map i.op m) =
        stalkMapOverSection M x U φ hxU W (i.le hxV) m :=
  fun {V W} i hxV m ↦ by
      let j : V ⊓ U ⟶ W ⊓ U := homOfLE (inf_le_inf i.le le_rfl)
      let k : Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U) ⟶
          Over.mk (homOfLE inf_le_right : W ⊓ U ⟶ U) := Over.homMk j
      have hm : M.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op (M.map i.op m) =
          M.map j.op (M.map (homOfLE inf_le_left : W ⊓ U ⟶ W).op m) := by
        simp only [← map_comp_apply]
        congr 1
      exact (congrArg (fun t ↦ TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩
        (φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U))) t)) hm).trans
          ((congrArg (TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩)
            (naturality_apply φ k.op _)).trans
              (TopCat.Presheaf.germ_res_apply N.presheaf j x ⟨hxV, hxU⟩ _))

private theorem stalkMapOverSection_smul (hxU : x ∈ U) :
    ∀ (V : Opens X) (hxV : x ∈ V) (r : R.obj (op V)) (m : M.obj (op V)),
      stalkMapOverSection M x U φ hxU V hxV (r • m) =
        R.germ V x hxV r • stalkMapOverSection M x U φ hxU V hxV m :=
  fun V hxV r m ↦ by
      refine (congrArg (fun t ↦ TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩
        (φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U))) t))
          (M.map_smul (homOfLE inf_le_left : V ⊓ U ⟶ V).op r m)).trans ?_
      refine (congrArg (TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩)
        ((φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))).hom.map_smul _ _)).trans ?_
      exact (N.germ_ringCat_smul (R := R) x (V ⊓ U) ⟨hxV, hxU⟩ _ _).trans
        (congrArg (fun t ↦ t • TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩
          (φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))
            (M.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op m)))
          (R.germ_res_apply (homOfLE inf_le_left) x ⟨hxV, hxU⟩ r))

/-- A morphism defined on the slice over a neighborhood induces a map on stalks at every
point of that neighborhood. -/
def stalkMapOver (hxU : x ∈ U) :
    ↑(TopCat.Presheaf.stalk M.presheaf x) →ₗ[R.stalk x]
      ↑(TopCat.Presheaf.stalk N.presheaf x) :=
  M.stalkLift x (stalkMapOverSection M x U φ hxU)
    (stalkMapOverSection_res M x U φ hxU) (stalkMapOverSection_smul M x U φ hxU)

/-- The stalk map of a local morphism is computed on any representative inside its domain. -/
theorem stalkMapOver_germ (hxU : x ∈ U) (V : Opens X) (i : V ⟶ U) (hxV : x ∈ V)
    (m : M.obj (op V)) :
    stalkMapOver M x U φ hxU (TopCat.Presheaf.germ M.presheaf V x hxV m) =
      TopCat.Presheaf.germ N.presheaf V x hxV (φ.app (op (Over.mk i)) m) := by
  let k : Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U) ⟶ Over.mk i :=
    Over.homMk (homOfLE inf_le_left)
  have hg : stalkMapOver M x U φ hxU (TopCat.Presheaf.germ M.presheaf V x hxV m) =
      TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩
        (φ.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))
          (M.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op m)) := by
    exact M.stalkLift_germ x (stalkMapOverSection M x U φ hxU)
      (stalkMapOverSection_res M x U φ hxU) (stalkMapOverSection_smul M x U φ hxU) V hxV m
  exact hg.trans ((congrArg (TopCat.Presheaf.germ N.presheaf (V ⊓ U) x ⟨hxV, hxU⟩)
      (naturality_apply φ k.op m)).trans
        (TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE inf_le_left) x ⟨hxV, hxU⟩ _))

end PresheafOfModules
