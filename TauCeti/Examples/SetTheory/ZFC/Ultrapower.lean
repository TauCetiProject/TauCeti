/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Ultrapower.Basic
public import TauCeti.SetTheory.ZFC.Ultrapower.Collapse
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.ZFC.Ordinal
import TauCeti.Order.Filter.Germ
import TauCeti.Order.Filter.Ultrafilter

/-!
# Examples: the ultrapower of the universe of sets

* Along a principal ultrafilter `pure a`, two functions have the same class in the ultrapower
  exactly when they agree at `a`, and membership in the ultrapower is well-founded.
* Along a nonprincipal ultrafilter on `ℕ`, the class of `n ↦ n` is a member of the image of `ω`
  under the diagonal embedding and differs from the image of every natural number: it is a
  nonstandard natural number. Membership in this ultrapower is not well-founded.
* In the collapsed ultrapower by a principal ultrafilter `pure a`, a function represents its value
  at `a`, and the embedding of the universe is the identity.
* The embedding of the universe into its collapsed ultrapower by a nonprincipal countably complete
  ultrafilter fixes the ordinals below the completeness of the ultrafilter, and moves the
  completeness.
-/

public section

open Filter FirstOrder FirstOrder.Language

universe u

namespace TauCeti.Examples.Ultrapower

/-- Along a principal ultrafilter, two functions have the same class in the ultrapower exactly when
they agree at its point. -/
example {I : Type} (a : I) (f g : I → ZFSet.{u}) :
    (f : ((pure a : Ultrafilter I) : Filter I).Product fun _ ↦ ZFSet.{u}) =
      (g : ((pure a : Ultrafilter I) : Filter I).Product fun _ ↦ ZFSet.{u}) ↔ f a = g a := by
  rw [Product.coe_eq_coe, Ultrafilter.coe_pure, eventually_pure]

/-- Along a principal ultrafilter, membership in the ultrapower is well-founded, since a principal
ultrafilter is countably complete. -/
example {I : Type} (a : I) :
    WellFounded ((pure a : Ultrafilter I).ultrapowerMem :
      ((pure a : Ultrafilter I) : Filter I).Product (fun _ ↦ ZFSet.{u}) → _ → Prop) :=
  inferInstance

variable (U : Ultrafilter ℕ)

/-- The class of the identity of `ℕ`, as a function to von Neumann naturals, is a member of the
image of `ω` under the diagonal embedding. -/
example : U.ultrapowerMem
    ((fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet) : (U : Filter ℕ).Product fun _ ↦ ZFSet.{u})
    (Ultraproduct.diagonal Language.set U ZFSet.{u} Ordinal.omega0.toZFSet) := by
  simp [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.natCast_lt_omega0]

/-- Along a nonprincipal ultrafilter on `ℕ`, the class of the identity of `ℕ` is not the image
under the diagonal embedding of any natural number. -/
example (hU : (U : Filter ℕ) ≤ cofinite) (m : ℕ) :
    ((fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet) : (U : Filter ℕ).Product fun _ ↦ ZFSet.{u}) ≠
      Ultraproduct.diagonal Language.set U ZFSet.{u} (m : Ordinal.{u}).toZFSet := by
  rw [Ultraproduct.diagonal_apply, Ne, Product.coe_eq_coe]
  intro h
  have hm : ∀ᶠ n in (U : Filter ℕ), n ≠ m := hU ((Set.finite_singleton m).compl_mem_cofinite)
  obtain ⟨n, hn, hnm⟩ := (h.and hm).exists
  exact hnm (by exact_mod_cast Ordinal.toZFSet_injective hn)

/-- Along a nonprincipal ultrafilter on `ℕ`, membership in the ultrapower is not well-founded. -/
example (hU : (U : Filter ℕ) ≤ cofinite) :
    ¬WellFounded (U.ultrapowerMem : (U : Filter ℕ).Product (fun _ ↦ ZFSet.{u}) → _ → Prop) := by
  rw [Ultrafilter.wellFounded_ultrapowerMem_iff]
  exact Filter.not_countableInterFilter_of_le_cofinite _ hU

/-- In the collapsed ultrapower by a principal ultrafilter, a function represents its value at the
point, and the embedding of the universe is the identity. -/
example {I : Type u} (a : I) (f : I → ZFSet.{u}) (x : ZFSet.{u}) :
    (pure a : Ultrafilter I).ultrapowerMk f = f a ∧
      ((pure a : Ultrafilter I).embedding x : ZFSet.{u}) = x := by
  simp

/-- The least ordinal moved by the embedding of the universe into its collapsed ultrapower by a
nonprincipal countably complete ultrafilter is the completeness of the ultrafilter. -/
example {I : Type u} (V : Ultrafilter I) [CountableInterFilter (V : Filter I)]
    (hV : ∀ a, V ≠ pure a) :
    (∀ a < V.completeness.ord, (V.embedding a.toZFSet : ZFSet.{u}) = a.toZFSet) ∧
      V.completeness.ord < (V.embedding V.completeness.ord.toZFSet : ZFSet.{u}).rank :=
  have := V.cardinalInterFilter_completeness
  ⟨fun _ ha ↦ V.embedding_toZFSet_of_lt_ord (Ordinal.lift_lt.2 ha),
    V.ord_completeness_lt_rank_embedding rfl hV⟩

end TauCeti.Examples.Ultrapower
