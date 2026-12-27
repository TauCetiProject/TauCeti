/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Gluing of elements and morphisms of finite projective modules

Let `R` be a presheaf of commutative rings on a category `C` and `f i : X i ⟶ S` a family of
morphisms. Suppose that `R` satisfies the sheaf condition for `f` (`Presieve.IsSheafFor`). Then
the same
is
true for every finite projective module over `R(S)`, by the coordinates of a dual basis, and the
functor from finite projective modules over `R(S)` to descent data along `f` is fully faithful.

The sheaf condition is stated for all pairs of morphisms to the members of the family instead of for
fibre products, so `C` need not have fibre products.

## Main definitions

* `TauCeti.finiteProjectiveOver.HasScalarGluing` asks for existence of compatible lifts.

## Main statements

* `TauCeti.finiteProjectiveOver.HasScalarGluing.exists_oneTmul_eq`,
  `TauCeti.finiteProjectiveOver.eq_of_forall_of_injective`: gluing elements of a finite projective
  module.
* `TauCeti.finiteProjectiveOver.full_of_isSheafFor`,
  `TauCeti.finiteProjectiveOver.faithful_of_injective`:
  descent of morphisms.
* `TauCeti.finiteProjectiveOver.isEquivalence_toDescentData_of_subsingleton`: the case of zero
  rings.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, directory `drafts/W2` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N), the descent of morphisms of
  modules.
-/

public section

open CategoryTheory.Functor (finiteProjectiveOver)

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor (mapCompIso)
open CategoryTheory.Pseudofunctor.DescentData (homApp homApp_comm objIsoMk toDescentData_map_eq_iff)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {ι : Type t} {S : C}
  {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The presieve sheaf condition in terms of compatible sections of a ring presheaf. -/
theorem isSheafFor_iff :
    Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f) ↔
      ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
        u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
          ∃! a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i := by
  rw [Presieve.isSheafFor_arrows_iff]
  exact ⟨fun h c hc ↦ h c fun i j Y u v ↦ hc u v,
    fun h c hc ↦ h c fun Y i j u v ↦ hc i j Y u v⟩

/-- Scalar existence suffices for gluing, independently of uniqueness. -/
def HasScalarGluing (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
    u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
      ∃ a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i

theorem hasScalarGluing_of_isSheafFor
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    HasScalarGluing R f := fun c hc ↦ (isSheafFor_iff.mp h c hc).exists

theorem HasScalarGluing.exists_lift (h : HasScalarGluing R f) {c : ∀ i, R.obj (op (X i))}
    (hc : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) :
    ∃ a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i := h c hc

/-- A sheaf has jointly injective scalar restriction maps. -/
theorem injective_of_isSheafFor
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    Function.Injective (fun a : R.obj (op S) ↦ fun i ↦ (R.map (f i).op).hom a) := by
  intro a b hab
  refine (isSheafFor_iff.mp h (fun i ↦ (R.map (f i).op).hom a) ?_).unique
    (fun _ ↦ rfl) (fun i ↦ congrFun hab.symm i)
  intro Y i j u v huv
  rw [Functor.map_map_apply_op R rfl, Functor.map_map_apply_op R huv.symm]

/-- An element of a finite projective module `M` over `S` is determined by its restrictions to the
`X i`. -/
theorem eq_of_forall_of_injective
    (h : Function.Injective (fun a : R.obj (op S) ↦ fun i ↦ (R.map (f i).op).hom a))
    (M : Fiber R S) {m m' : carrier M}
    (hm : ∀ i, oneTmul (f i) M m = oneTmul (f i) M m') : m = m' := by
  obtain ⟨n, e, l, hl, -⟩ := exists_dualBasis M
  rw [← hl m, ← hl m']
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (· • e a) ?_
  apply h
  funext i
  exact (functional_oneTmul _ _ _).symm.trans
    ((congrArg (functional (f i) (l a)) (hm i)).trans (functional_oneTmul _ _ _))

/-- Compatible elements of the restrictions of a finite projective module `M` to the `X i` come from
an element of `M`. -/
theorem HasScalarGluing.exists_oneTmul_eq (h : HasScalarGluing R f) (M : Fiber R S)
    {t : ∀ i, carrier (pullbackObj (f i) M)}
    (ht : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q), restrict (f i) u q hu M (t i) = restrict (f j) v q hv M (t j)) :
    ∃ m, ∀ i, oneTmul (f i) M m = t i := by
  obtain ⟨n, e, l, -, hl⟩ := exists_dualBasis M
  choose a ha using fun b ↦ h (fun i ↦ functional (f i) (l b) (t i)) fun Y i j u v huv ↦ by
    rw [← functional_restrict (f i) u _ rfl, ← functional_restrict (f j) v _ huv.symm,
      ht _ u v rfl huv.symm]
  refine ⟨∑ b, a b • e b, fun i ↦ ?_⟩
  rw [map_sum, ← hl (f i) (t i)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [LinearMap.map_smulₛₗ, ha]

/-- Evaluate a commuting descent square on a section pulled back from the base.
The target transition may be the ordinary comparison or a twisted transition. -/
theorem linearMap_transition_oneTmul {M N : Fiber R S}
    {α : ∀ i, pullbackObj (f i) M ⟶ pullbackObj (f i) N} {Y : C} {q : Y ⟶ S} {i j : ι}
    {u : Y ⟶ X i} {v : Y ⟶ X j} {hu : u ≫ f i = q} {hv : v ≫ f j = q}
    {τ : pullbackObj u (pullbackObj (f i) N) ⟶ pullbackObj v (pullbackObj (f j) N)}
    (h : pullbackMap u (α i) ≫ τ =
      ((mapCompIso (finiteProjectiveOver R) (f i) u q hu M).inv ≫
        (mapCompIso (finiteProjectiveOver R) (f j) v q hv M).hom) ≫ pullbackMap v (α j))
    (x : carrier M) :
    linearMap τ (oneTmul u _ (linearMap (α i) (oneTmul (f i) M x))) =
      linearMap (mapCompIso (finiteProjectiveOver R) (f j) v q hv N).hom
        (restrict (f j) v q hv N (linearMap (α j) (oneTmul (f j) M x))) := by
  have h1 := congrArg (fun k ↦ linearMap k (oneTmul u _ (oneTmul (f i) M x))) h
  beta_reduce at h1
  rw [linearMap_comp_apply, linearMap_map_oneTmul, linearMap_comp_apply,
    linearMap_mapCompIso_inv_hom_oneTmul, linearMap_map_oneTmul,
    ← linearMap_mapCompIso_hom_restrict (f j) v q hv] at h1
  exact h1

private theorem exists_map_eq_of_isSheafFor
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f))
    {M M' : Fiber R S}
    (ψ : ((finiteProjectiveOver R).toDescentData f).obj M ⟶
      ((finiteProjectiveOver R).toDescentData f).obj M') :
    ∃ φ, ((finiteProjectiveOver R).toDescentData f).map φ = ψ := by
  have hg := hasScalarGluing_of_isSheafFor h
  have hi := injective_of_isSheafFor h
  choose φ hφ using fun m ↦ hg.exists_oneTmul_eq M'
    (t := fun i ↦ linearMap (homApp ψ i) (oneTmul (f i) M m)) fun Y q i j u v hu hv ↦ by
      have h1 := linearMap_transition_oneTmul (α := homApp ψ) (homApp_comm ψ q u v hu hv) m
      rw [linearMap_comp_apply, ← restrict_apply] at h1
      exact linearMap_injective_of_isIso _ h1
  let φ' : carrier M →ₗ[R.obj (op S)] carrier M' :=
    { toFun := φ
      map_add' m m' := eq_of_forall_of_injective hi M' fun i ↦ by simp only [map_add, hφ]
      map_smul' a m := eq_of_forall_of_injective hi M' fun i ↦ by
        simp only [LinearMap.map_smulₛₗ, hφ, map_smul, RingHom.id_apply] }
  refine ⟨homOfLinearMap φ', (toDescentData_map_eq_iff _ _).mpr fun i ↦ hom_ext fun m ↦ ?_⟩
  rw [linearMap_map_oneTmul, linearMap_homOfLinearMap]
  exact hφ m i

/-- If `R` satisfies the sheaf condition for `f`, then morphisms between finite projective modules
satisfy descent along `f`: a family of compatible morphisms over the `X i` comes from a morphism
over `S`. -/
theorem full_of_isSheafFor
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    ((finiteProjectiveOver R).toDescentData f).Full :=
  ⟨fun ψ ↦ exists_map_eq_of_isSheafFor h ψ⟩

/-- If scalar restrictions are jointly injective, then a morphism between finite projective modules
over `S` is determined by its restrictions to the `X i`. -/
theorem faithful_of_injective
    (h : Function.Injective (fun a : R.obj (op S) ↦ fun i ↦ (R.map (f i).op).hom a))
    : ((finiteProjectiveOver R).toDescentData f).Faithful where
  map_injective {M M' φ φ'} hφ := by
    refine linearMap_injective (LinearMap.ext fun m ↦ eq_of_forall_of_injective h M' fun i ↦ ?_)
    rw [← linearMap_map_oneTmul, ← linearMap_map_oneTmul]
    exact congrArg (fun k ↦ linearMap k (oneTmul (f i) M m))
      (((toDescentData_map_eq_iff φ _).mp hφ i).trans
        ((toDescentData_map_eq_iff φ' _).mp rfl i).symm)

/-- Multiplication by a section of the presheaf of rings. -/
private noncomputable def scalar (M : Fiber R S) (a : R.obj (op S)) : M ⟶ M :=
  homOfLinearMap (a • LinearMap.id)

private theorem linearMap_scalar (M : Fiber R S) (a : R.obj (op S)) (x : carrier M) :
    linearMap (scalar M a) x = a • x := by rw [scalar, linearMap_homOfLinearMap]; rfl

private theorem pullbackMap_scalar {Y : C} (u : Y ⟶ S) (M : Fiber R S) (a : R.obj (op S)) :
    pullbackMap u (scalar M a) = scalar (pullbackObj u M) ((R.map u.op).hom a) := by
  refine hom_ext fun x ↦ ?_
  rw [linearMap_map_oneTmul, linearMap_scalar, linearMap_scalar, LinearMap.map_smulₛₗ]

/-- Compatible scalars act on every descent datum. -/
private noncomputable def scalarOfCompatible (D : (finiteProjectiveOver R).DescentData f)
    (c : ∀ i, R.obj (op (X i)))
    (hc : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) : D ⟶ D where
  hom i := scalar (D.obj i) (c i)
  comm Y q i j u v hu hv := by
    -- Express the descent datum projections as pullbacks to apply pullbackMap_scalar.
    change pullbackMap u (scalar (D.obj i) (c i)) ≫ D.hom q u v hu hv =
      D.hom q u v hu hv ≫ pullbackMap v (scalar (D.obj j) (c j))
    refine linearMap_injective (LinearMap.ext fun x ↦ ?_)
    rw [pullbackMap_scalar, pullbackMap_scalar, linearMap_comp_apply, linearMap_comp_apply,
      linearMap_scalar, linearMap_scalar, map_smul, hc u v (hu.trans hv.symm)]

/-- Descent of morphisms of finite projective modules implies the sheaf condition for the ring. -/
theorem isSheafFor_of_full_of_faithful [((finiteProjectiveOver R).toDescentData f).Full]
    [((finiteProjectiveOver R).toDescentData f).Faithful] :
    Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f) := by
  rw [isSheafFor_iff]
  intro c hc
  let M := ofModule S R (R.obj (op S))
  let e := ofModuleEquiv S R (R.obj (op S))
  let F := (finiteProjectiveOver R).toDescentData f
  obtain ⟨φ, hφ⟩ := F.map_surjective (scalarOfCompatible (F.obj M) c hc)
  -- Evaluating the equality on component i computes the pullback of φ.
  have hφ' (i) : pullbackMap (f i) φ = scalar (pullbackObj (f i) M) (c i) :=
    congrArg (fun g ↦ g.hom i) hφ
  refine ⟨e (linearMap φ (e.symm 1)), fun i ↦ ?_, fun a ha ↦ ?_⟩
  · -- Express the equivalence as a linear functional to apply functional_oneTmul.
    change (R.map (f i).op).hom (e.toLinearMap _) = _
    rw [← functional_oneTmul, ← linearMap_map_oneTmul, hφ', linearMap_scalar, map_smul,
      functional_oneTmul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      map_one, smul_eq_mul, mul_one]
  · have h : scalar M a = φ := by
      refine F.map_injective (Pseudofunctor.DescentData.hom_ext fun i ↦ ?_)
      -- Express the descent datum projections as pullbacks to apply pullbackMap_scalar.
      change pullbackMap (f i) (scalar M a) = pullbackMap (f i) φ
      rw [pullbackMap_scalar, ha, hφ']
    rw [← h, linearMap_scalar, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- When the base ring `R(S)` vanishes, descent along every family over `S` is effective. -/
theorem isEquivalence_toDescentData_of_subsingleton [Subsingleton (R.obj (op S))] :
    ((finiteProjectiveOver R).toDescentData f).IsEquivalence := by
  have hsub {Y : C} (q : Y ⟶ S) (M : Fiber R Y) : Subsingleton (carrier M) :=
    let _ : Module (R.obj (op S)) (carrier M) := Module.compHom _ (R.map q.op).hom
    Module.subsingleton (R.obj (op S)) _
  have hhom {Y : C} (q : Y ⟶ S) (M N : Fiber R Y) : Subsingleton (M ⟶ N) :=
    have := hsub q N
    ⟨fun _ _ ↦ linearMap_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  exact
    { faithful := ⟨fun {M N} _ _ _ ↦ (hhom (𝟙 S) M N).elim _ _⟩
      full := ⟨fun ψ ↦ ⟨homOfLinearMap 0,
        (toDescentData_map_eq_iff _ ψ).mpr fun i ↦ (hhom (f i) _ _).elim _ _⟩⟩
      essSurj := ⟨fun D ↦ ⟨ofModule S R PUnit, ⟨objIsoMk (fun i ↦
        { hom := homOfLinearMap 0
          inv := homOfLinearMap 0
          hom_inv_id := (hhom (f i) _ _).elim _ _
          inv_hom_id := (hhom (f i) _ _).elim _ _ }) fun _ q _ _ _ _ _ _ ↦
          (hhom q _ _).elim _ _⟩⟩⟩ }

end TauCeti.finiteProjectiveOver
