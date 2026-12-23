/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import TauCeti.Algebra.Coalgebra.Comodule.Inverse
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Injectivity of a comodule is tested on finitely generated comodules

Let `C` be a coalgebra over a commutative Noetherian ring `k`, projective as a `k`-module; over a
field every coalgebra is projective. A `C`-comodule `J` is injective as soon as every morphism
`V → J` extends along every injective morphism `V → W` of finitely generated comodules, that is, as
soon as `Hom(-, J)` is exact on finitely generated comodules. This is the analogue of Baer's
criterion for comodules.

The proof applies Zorn's lemma to partial extensions. Let `i : X → Y` be injective and let
`f : X → J` be a morphism. A partial extension is given by its graph, a subcomodule `Γ` of `Y × J`
that contains the graph of `f` and in which the first coordinate determines the second. Let `Γ` be
maximal and let `y` be an element of `Y`. By local finiteness `y` lies in a finitely generated
subcomodule `F` of `Y`. The part of `Γ` over `F` is finitely generated, so its second projection
extends to `F → J`, and the graph of this extension lies in `Γ` by maximality. So `Γ` is the graph
of a morphism `Y → J`.

## Main results

* `TauCeti.ComoduleCat.injective_iff_forall_finite`: over a projective coalgebra over a commutative
  Noetherian ring, a comodule is injective if and only if morphisms to it extend along injective
  morphisms of finitely generated comodules.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.
* E. Cline, B. Parshall, L. Scott, *Induced modules and affine quotients*, Math. Ann. **230**
  (1977), 1–14.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w

variable {k : Type u} [CommRing k] {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

-- The product coaction is not a global instance; see `Comodule.Prod`.
attribute [local instance] Comodule.Prod

section Graph

variable {Y J : Type w} [AddCommGroup Y] [Module k Y] [Comodule k C Y]
  [AddCommGroup J] [Module k J] [Comodule k C J]

/-- In a subcomodule of `Y × J` in which only `0` lies over `0`, the first coordinate determines
the second. -/
private theorem eq_of_fst_eq {Γ : Subcomodule k C (Y × J)} (hΓ : ∀ a, ((0 : Y), a) ∈ Γ → a = 0)
    {p q : Y × J} (hp : p ∈ Γ) (hq : q ∈ Γ) (h : p.1 = q.1) : p = q := by
  have hsub : p - q ∈ Γ := Γ.toSubmodule.sub_mem hp hq
  have h0 : p - q = (0, p.2 - q.2) := Prod.ext (by simp [h]) (by simp)
  exact Prod.ext h (sub_eq_zero.1 (hΓ _ (h0 ▸ hsub)))

variable [IsNoetherianRing k] [Module.Projective k C]
  -- Morphisms to `J` extend along injective morphisms of finitely generated comodules.
  (hJ : ∀ (V W : Type w) [AddCommMonoid V] [Module k V] [Comodule k C V] [Module.Finite k V]
    [AddCommMonoid W] [Module k W] [Comodule k C W] [Module.Finite k W]
    (i : Comodule.Hom k C V W), Function.Injective i →
      ∀ f : Comodule.Hom k C V J, ∃ g : Comodule.Hom k C W J, g.comp i = f)

include hJ

/-- A partial extension, given by its graph `Γ`, extends to a finitely generated subcomodule `F`:
there is a morphism `g : F → J` that agrees with `Γ` over `F`. -/
private theorem exists_hom_of_graph
    {Γ : Subcomodule k C (Y × J)} (hΓ : ∀ a, ((0 : Y), a) ∈ Γ → a = 0)
    (F : Subcomodule k C Y) [Module.Finite k F] :
    ∃ g : Comodule.Hom k C F J, ∀ p ∈ Γ, ∀ hp : p.1 ∈ F, g ⟨p.1, hp⟩ = p.2 := by
  let P := F.comap ((Comodule.prodFst (R := k) (C := C) (M := Y) (N := J)).comp Γ.subtype)
  have hP (x : Γ) : x ∈ P ↔ x.val.1 ∈ F := by
    simp only [P, Subcomodule.mem_comap, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
      Comodule.prodFst_apply]
  let q : Comodule.Hom k C P Y := (Comodule.prodFst.comp Γ.subtype).comp P.subtype
  have hq (x : P) : q x = (x : Γ).val.1 := by
    simp only [q, Comodule.Hom.comp_apply, Subcomodule.subtype_apply, Comodule.prodFst_apply]
  let i : Comodule.Hom k C P F := q.codRestrict F fun x ↦ by
    rw [hq]
    exact (hP x).1 x.property
  have hi (x : P) : (i x : Y) = (x : Γ).val.1 := by
    rw [Comodule.Hom.codRestrict_apply, hq]
  have hinj : Function.Injective i := fun x y hxy ↦ Subtype.ext <| Subtype.ext <|
    eq_of_fst_eq hΓ x.val.property y.val.property (by rw [← hi, ← hi, hxy])
  have : Module.Finite k P := Module.Finite.of_injective i.toLinearMap hinj
  obtain ⟨g, hg⟩ := hJ P F i hinj ((Comodule.prodSnd.comp Γ.subtype).comp P.subtype)
  refine ⟨g, fun p hp hpF ↦ ?_⟩
  let x : P := ⟨⟨p, hp⟩, (hP _).2 hpF⟩
  have hx : i x = ⟨p.1, hpF⟩ := Subtype.ext (hi x)
  have h := DFunLike.congr_fun hg x
  simpa only [Comodule.Hom.comp_apply, hx, Subcomodule.subtype_apply, Comodule.prodSnd_apply]
    using h

/-- A maximal partial extension is defined on all of `Y`. -/
private theorem exists_mem_of_maximal
    {Γ : Subcomodule k C (Y × J)} (hΓ : ∀ a, ((0 : Y), a) ∈ Γ → a = 0)
    (hmax : ∀ Γ' : Subcomodule k C (Y × J), (∀ a, ((0 : Y), a) ∈ Γ' → a = 0) → Γ ≤ Γ' → Γ' ≤ Γ)
    (y : Y) : ∃ a, (y, a) ∈ Γ := by
  obtain ⟨F, hF, hy⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := C) y
  have : Module.Finite k F := Module.Finite.equiv F.toSubmoduleEquiv.symm
  obtain ⟨g, hg⟩ := exists_hom_of_graph hJ hΓ F
  let e : Comodule.Hom k C F (Y × J) := Comodule.prodLift F.subtype g
  refine ⟨g ⟨y, hy⟩, hmax (Γ ⊔ e.range) (fun a ha ↦ ?_) le_sup_left <|
    (le_sup_right : e.range ≤ Γ ⊔ e.range) <| Comodule.Hom.mem_range.2 ⟨⟨y, hy⟩, ?_⟩⟩
  · obtain ⟨p, hp, _, hz, hpz⟩ := Subcomodule.mem_sup.1 ha
    obtain ⟨z, rfl⟩ := Comodule.Hom.mem_range.1 hz
    simp only [e, Comodule.prodLift_apply, Subcomodule.subtype_apply, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add] at hpz
    have hp1 : p.1 = ((-z : F) : Y) := by simpa using eq_neg_of_add_eq_zero_left hpz.1
    have hpF : p.1 ∈ F := hp1 ▸ (-z).property
    have hz' : (⟨p.1, hpF⟩ : F) = -z := Subtype.ext hp1
    rw [← hpz.2, ← hg p hp hpF, hz', map_neg, neg_add_cancel]
  · simp only [e, Comodule.prodLift_apply, Subcomodule.subtype_apply]

/-- The extension step of the criterion: a morphism `f : X → J` extends along an injective
morphism `i : X → Y`. -/
private theorem exists_comp_eq_of_forall_finite {X : Type w} [AddCommGroup X] [Module k X]
    [Comodule k C X]
    (i : Comodule.Hom k C X Y) (hi : Function.Injective i) (f : Comodule.Hom k C X J) :
    ∃ g : Comodule.Hom k C Y J, g.comp i = f := by
  let e : Comodule.Hom k C X (Y × J) := Comodule.prodLift i f
  have he (x : X) : e x = (i x, f x) := Comodule.prodLift_apply i f x
  -- The partial extensions, given by their graphs.
  let S : Set (Subcomodule k C (Y × J)) := {Γ | ∀ a, ((0 : Y), a) ∈ Γ → a = 0}
  obtain ⟨Γ, hΓe, hΓ⟩ := zorn_le_nonempty₀ S (fun c hcS hc Γ hΓ ↦
      ⟨sSup c, fun a ha ↦ by
        obtain ⟨Δ, hΔ, hΔa⟩ := (Subcomodule.mem_sSup_of_directedOn ⟨Γ, hΓ⟩ hc.directedOn).1 ha
        exact hcS hΔ a hΔa, fun Δ hΔ ↦ le_sSup hΔ⟩) e.range (fun a ha ↦ by
      obtain ⟨x, hx⟩ := Comodule.Hom.mem_range.1 ha
      simp only [he, Prod.mk.injEq] at hx
      rw [← hx.2, hi (hx.1.trans (map_zero i).symm), map_zero])
  -- The maximal graph `Γ` projects isomorphically onto `Y`.
  let q : Comodule.Hom k C Γ Y := Comodule.prodFst.comp Γ.subtype
  have hq (x : Γ) : q x = x.val.1 := by
    simp only [q, Comodule.Hom.comp_apply, Subcomodule.subtype_apply, Comodule.prodFst_apply]
  have hqinj : Function.Injective q := fun x y hxy ↦
    Subtype.ext (eq_of_fst_eq hΓ.prop x.property y.property (by rw [← hq, ← hq, hxy]))
  have hqbij : Function.Bijective q := ⟨hqinj, fun y ↦ by
    obtain ⟨a, ha⟩ := exists_mem_of_maximal hJ hΓ.prop (fun _ h h' ↦ hΓ.le_of_ge h h') y
    exact ⟨⟨(y, a), ha⟩, hq _⟩⟩
  refine ⟨(Comodule.prodSnd.comp Γ.subtype).comp (q.inverse hqbij), Comodule.Hom.ext fun x ↦ ?_⟩
  have hx : e x ∈ Γ := hΓe (Comodule.Hom.mem_range.2 ⟨x, rfl⟩)
  have hqx : q ⟨e x, hx⟩ = i x := (hq _).trans (congrArg Prod.fst (he x))
  have hs : q.inverse hqbij (i x) = ⟨e x, hx⟩ := by
    rw [← hqx, Comodule.Hom.inverse_apply_apply]
  simp only [Comodule.Hom.comp_apply, hs, he, Subcomodule.subtype_apply, Comodule.prodSnd_apply]

end Graph

namespace ComoduleCat

/-- **Injectivity is tested on finitely generated comodules.** Let `C` be a coalgebra over a
commutative Noetherian ring `k` that is projective as a `k`-module, for example any coalgebra over a
field. A `C`-comodule `J` is injective if and only if every morphism `V → J` extends along every
injective morphism `V → W` of finitely generated comodules. -/
theorem injective_iff_forall_finite [IsNoetherianRing k] [Module.Projective k C]
    (J : ComoduleCat.{u, v, w} k C) :
    Injective J ↔ ∀ (V W : ComoduleCat.{u, v, w} k C) [Module.Finite k V] [Module.Finite k W]
      (i : V ⟶ W), Function.Injective i → ∀ f : V ⟶ J, ∃ g : W ⟶ J, i ≫ g = f := by
  refine ⟨fun _ V W _ _ i hi f ↦ ?_, fun hJ ↦ ⟨fun {X Y} f i _ ↦ ?_⟩⟩
  · have : Mono i := ConcreteCategory.mono_of_injective i hi
    exact ⟨Injective.factorThru f i, Injective.comp_factorThru f i⟩
  · have hi : Function.Injective i := (ModuleCat.mono_iff_injective _).1
      (inferInstance : Mono ((forget₂ (ComoduleCat.{u, v, w} k C) (ModuleCat.{w} k)).map i))
    exact exists_comp_eq_of_forall_finite
      (fun V W _ _ _ _ _ _ _ _ i hi f ↦ hJ (.of k C V) (.of k C W) i hi f) i hi f

end ComoduleCat

end TauCeti
