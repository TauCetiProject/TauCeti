/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterFamily
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
import Mathlib.Order.Minimal

/-!
# Finite induction on parameter subcomplexes

We induct by successively allowing all parameters at the simplices with a given
maximal remaining fiber. These simplices together with their faces form a region
above which the unknown values can be supplied by one product extension.
-/

open CategoryTheory MonoidalCategory Simplicial SSet

universe u

namespace SSet.ParameterFamily

variable {X Y Q : SSet.{u}} (F : ParameterFamily X Y) (K : X.Subcomplex)

/-- The collection of parameter subcomplexes used over `K`. -/
@[expose]
public def fibers : Set Y.Subcomplex :=
  {U | ∃ n, ∃ x : X.obj n, x ∈ K.obj n ∧ F.fiber x = U}

/-- Induction by enlarging a subcomplex on which all parameters have already been
admitted. At each step, over the new locus and outside the old subcomplex the
allowed parameters are a single fixed subcomplex. -/
public theorem induction (hfin : (F.fibers K).Finite) (M : X.Subcomplex → Prop)
    (done : ∀ D, K ≤ D → M D)
    (step : ∀ D U, U ∈ F.fibers K →
      (∀ {n} (x : X.obj n), x ∈ (F.locus K U).obj n → x ∉ D.obj n → F.fiber x = U) →
      M (D ⊔ F.locus K U) → M D)
    (D : X.Subcomplex) : M D := by
  classical
  suffices ∀ V : Finset Y.Subcomplex, (∀ U ∈ V, U ∈ F.fibers K) →
      ∀ D : X.Subcomplex, (∀ {n} (x : X.obj n), x ∈ K.obj n → x ∉ D.obj n → F.fiber x ∈ V) →
        M D by
    exact this hfin.toFinset (fun _ h => hfin.mem_toFinset.mp h) D
      (fun x hx _ => hfin.mem_toFinset.mpr ⟨_, x, hx, rfl⟩)
  intro V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro hv D hd
    by_cases h : V.Nonempty
    · obtain ⟨U, hu, hmax⟩ := Finset.exists_maximal h
      refine step D U (hv U hu) ?_ ?_
      · exact fun x hx hn => le_antisymm (hmax (hd x hx.1 hn) hx.2) hx.2
      · refine ih (V.erase U) (Finset.erase_ssubset hu)
          (fun W hw => hv W (Finset.erase_subset _ _ hw)) _ ?_
        intro n x hx hn
        refine Finset.mem_erase.mpr ⟨?_, hd x hx (fun e => hn (Or.inl e))⟩
        exact fun e => hn (Or.inr ⟨hx, e.ge⟩)
    · refine done D ?_
      intro n x hx
      by_contra hn
      exact h ⟨_, hd x hx hn⟩

variable {F K} {D : X.Subcomplex} [Q.Quasicategory]

/-- Once all parameters are available over `K`, it suffices to extend the
diagram in the other variable along an inner anodyne inclusion. The specified
vertices ensure that no further parameter edges need to be tested. -/
public theorem exists_extension_of_le (hk : innerAnodyneExtensions K.ι)
    (hv : ∀ x : X _⦋0⦌, x ∈ K.obj _) (hd : K ≤ D)
    {f : (F.region K D : SSet) ⟶ Q} (hf : Subcomplex.SharpOn f) :
    ∃ t : Y ⊗ X ⟶ Q, (∀ (e : Y _⦋1⦌) (x : X _⦋0⦌),
      (Edge.mk' (t.app _ (e, X.σ 0 x))).IsEquivalence) ∧ (F.region K D).ι ≫ t = f := by
  let j : Y ⊗ (K : SSet) ⟶ F.region K D := Subcomplex.lift (Y ◁ K.ι) (by
    rintro n _ ⟨⟨y, x⟩, rfl⟩
    exact ⟨x.property, Or.inl (hd _ x.property)⟩)
  have := hk.whiskerLeft Y _ (mem_innerFibrations (Limits.terminal.from Q))
  have sq : CommSq (j ≫ f) (Y ◁ K.ι) (Limits.terminal.from Q)
      (Limits.terminal.from (Y ⊗ X)) := ⟨Subsingleton.elim _ _⟩
  have he : (F.region K D).ι ≫ sq.lift = f := by
    ext n s : 4
    exact congrArg (fun g : Y ⊗ (K : SSet) ⟶ Q =>
      g.app n (s.val.1, ⟨s.val.2, s.property.1⟩)) sq.fac_left
  refine ⟨sq.lift, ?_, he⟩
  intro e x
  have hx := K.map (SimplexCategory.σ (0 : Fin 1)).op (hv x)
  have hs := hf e x ⟨hx, Or.inl (hd _ hx)⟩
  rw [← he] at hs
  exact hs

end SSet.ParameterFamily
