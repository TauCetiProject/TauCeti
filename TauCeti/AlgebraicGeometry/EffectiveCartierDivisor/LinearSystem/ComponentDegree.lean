/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ComponentDegree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem

/-!
# Dimension of a linear system with nonpositive component degrees

Let D be a reduced preconnected effective Cartier divisor with a locally finite closed
cover by proper integral curves. Suppose L = 𝒪_X(D) has nonpositive degree on each
covering curve. If the normal bundle is nontrivial, then h⁰(X, L) = h⁰(X, 𝒪_X).

For a trivial normal bundle, `LinearSystem.lean` gives the additional summand h⁰(D, 𝒪_D)
when H¹(X, 𝒪_X) vanishes and H⁰(X, L) is finite-dimensional.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u v

open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Let L = 𝒪_X(D) for an effective Cartier divisor D.
Let D be reduced and preconnected with a locally finite closed cover by proper integral
curves on which L has nonpositive degree. If its normal bundle is nontrivial, then
h⁰(X, L) = h⁰(X, 𝒪_X). -/
theorem finrank_cohomology_zero_eq_finrank_unit_of_eulerDegree_pullback_nonpos_of_mk_ne_one
    {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [PreconnectedSpace I.subscheme] [IsReduced I.subscheme]
    {ι : Type v} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ I.subscheme)
    [∀ i, (Y i).Over (Spec (.of k))] [∀ i, IsIntegral (Y i)]
    [∀ i, IsProper (Y i ↘ Spec (.of k))] [∀ i, RelativeDimensionLE 1 (Y i ↘ Spec (.of k))]
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : I.subscheme, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((InvertibleSheaf.pullback (f i)).obj
      ((InvertibleSheaf.pullback I.subschemeι).obj L)).eulerDegree k ≤ 0)
    (h : LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj L) ≠ 1) :
    Module.finrank k (Cohomology L.obj 0) = Module.finrank k (Cohomology (𝟙_ X.Modules) 0) := by
  let N := (InvertibleSheaf.pullback I.subschemeι).obj L
  have hz := N.subsingleton_of_eulerDegree_pullback_nonpos_of_ne_one f k hc hl hcover hd h
  dsimp only [N] at hz
  rw [InvertibleSheaf.pullback_obj_obj] at hz
  obtain ⟨t⟩ := I.nonempty_tensor_sheaf_iso_unit L hI hL
  rw [← finrank_cohomology_congr k t 0]
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have he : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  rw [← he]
  symm
  apply I.finrank_cohomology_zero_tensor_eq_of_pullbackSectionsLE_eq_zero k E
  rw [he]
  exact fun _ ↦ Subsingleton.elim _ _

end TauCeti.AlgebraicGeometry.InvertibleSheaf
