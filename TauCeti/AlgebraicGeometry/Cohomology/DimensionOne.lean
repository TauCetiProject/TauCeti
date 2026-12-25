/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.AffineOpen

/-!
# Vanishing of quasi-coherent cohomology in dimension at most one

Let `X` be a scheme whose underlying space is Noetherian of dimension at most one and whose
diagonal is affine, for instance a separated scheme of finite type over a field of dimension at
most one, reducible and nonreduced ones included. Then every quasi-coherent sheaf `M` on `X` has
`Hⁿ(X, M) = 0` for all `n ≥ 2`: cohomology vanishes above the dimension of `X`. This is the
quasi-coherent case of Grothendieck's vanishing theorem, which holds for all abelian sheaves on a
Noetherian space; for quasi-coherent sheaves it follows from Mayer–Vietoris sequences alone.

The scheme `X` has an affine open `U` whose complement is a finite set `{z₁, …, z_m}` of closed
points (`AlgebraicGeometry.Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints`). Each
`zᵢ` has an affine open neighbourhood `Vᵢ` containing no other `zⱼ`, so that `Vᵢ ⊓ Vⱼ ⊆ U` for
`i ≠ j`. Adding the `Vᵢ` to `U` one at a time, the open `W = U ⊔ V₁ ⊔ ⋯ ⊔ Vᵢ₋₁` meets `Vᵢ` in
the affine open `U ⊓ Vᵢ`. Quasi-coherent sheaves have no higher cohomology on affine opens, so the
Mayer–Vietoris sequence of `W` and `Vᵢ` shows that `Hⁿ(W ⊔ Vᵢ, M)` vanishes for `n ≥ 2` once
`Hⁿ(W, M)` does.

No regularity, irreducibility or reducedness is assumed: this is the vanishing statement that makes
Euler characteristics `χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` additive on every proper scheme of
dimension at most one over a field.

## Main declarations

* `Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one`:
  `Hⁿ(X, M) = 0` for `n ≥ 2` and `M` quasi-coherent on a Noetherian scheme of dimension at most
  one with affine diagonal.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Theorem 2.7 (Grothendieck vanishing).
* [The Stacks Project, Lemma 30.4.2 (01XD)](https://stacks.math.columbia.edu/tag/01XD), vanishing
  of quasi-coherent cohomology from a finite affine cover.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

/-- Mayer–Vietoris induction for an affine open `U` together with affine opens `V z`, indexed by
points `z` outside `U`, such that the only point outside `U` lying in `V z` is `z`. Then the union
of `U` with finitely many of the `V z` has no quasi-coherent cohomology in degrees at least two:
each new `V z` meets the union built so far in the affine open `U ⊓ V z`. -/
private theorem subsingleton_cohomologyOn_sup_iSup [M.IsQuasicoherent]
    [IsAffineHom (pullback.diagonal (terminal.from X))] {U : X.Opens} (hU : IsAffineOpen U)
    {V : X → X.Opens} (hV : ∀ z, IsAffineOpen (V z)) (hVU : ∀ z y, y ∈ V z → y ∉ U → y = z)
    (t : Finset X) (m : ℕ) :
    Subsingleton (cohomologyOn M (m + 2) (U ⊔ ⨆ z ∈ t, V z)) := by
  classical
  induction t using Finset.induction_on generalizing m with
  | empty => simpa using subsingleton_cohomologyOn_succ_of_isAffineOpen M hU (m + 1)
  | insert z t hz ih =>
    have hsup : U ⊔ ⨆ y ∈ insert z t, V y = (U ⊔ ⨆ y ∈ t, V y) ⊔ V z := by
      rw [Finset.iSup_insert, sup_comm (V z), sup_assoc]
    -- The union built so far meets `V z` inside `U`, as no `V y` with `y ∈ t` contains `z`.
    have hinf : (U ⊔ ⨆ y ∈ t, V y) ⊓ V z = U ⊓ V z := by
      refine le_antisymm (fun x hx ↦ ?_) (inf_le_inf_right _ le_sup_left)
      obtain ⟨hxW, hxV⟩ := Opens.mem_inf.mp hx
      refine Opens.mem_inf.mpr ⟨?_, hxV⟩
      by_contra hxU
      obtain hxU' | hxt := Opens.mem_sup.mp hxW
      · exact hxU hxU'
      · obtain ⟨y, hy⟩ := Opens.mem_iSup.mp hxt
        obtain ⟨hyt, hxy⟩ := Opens.mem_iSup.mp hy
        exact hz ((hVU z x hxV hxU).symm.trans (hVU y x hxy hxU) ▸ hyt)
    rw [hsup]
    refine subsingleton_cohomologyOn_sup_succ M (m + 1) ?_ (ih m) ?_
    · rw [hinf]
      exact subsingleton_cohomologyOn_succ_of_isAffineOpen M (hU.inf (hV z)) m
    · exact subsingleton_cohomologyOn_succ_of_isAffineOpen M (hV z) (m + 1)

/-- **Vanishing of quasi-coherent cohomology above dimension one.** On a scheme with affine
diagonal (for instance a separated one) whose underlying space is Noetherian of dimension at most
one, a quasi-coherent sheaf of modules has no cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one [M.IsQuasicoherent]
    [IsAffineHom (pullback.diagonal (terminal.from X))] [NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology M n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨U, hU, -, hfin, hcl⟩ := exists_isAffineOpen_finite_compl_subset_closedPoints hX
  -- Each point `z` outside `U` has an affine neighbourhood containing no other point outside `U`.
  have hV (z : X) : ∃ V : X.Opens, IsAffineOpen V ∧ (z ∉ U → z ∈ V) ∧
      ∀ y ∈ V, y ∉ U → y = z := by
    by_cases hz : z ∈ U
    · exact ⟨⊥, isAffineOpen_bot X, fun h ↦ (h hz).elim, fun y hy ↦ hy.elim⟩
    have hclosed : IsClosed ((U : Set X)ᶜ \ {z}) := by
      rw [← Set.biUnion_of_singleton ((U : Set X)ᶜ \ {z})]
      exact hfin.sdiff.isClosed_biUnion fun y hy ↦ hcl hy.1
    obtain ⟨V, hV, hzV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
      (U := ⟨_, hclosed.isOpen_compl⟩) (x := z) (by simp)
    refine ⟨V, hV, fun _ ↦ hzV, fun y hy hyU ↦ ?_⟩
    by_contra hyz
    exact hVsub hy ⟨hyU, hyz⟩
  choose V hVaff hzV hVU using hV
  have htop : U ⊔ ⨆ z ∈ hfin.toFinset, V z = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ Opens.mem_sup.mpr ?_
    by_cases hx : x ∈ U
    · exact .inl hx
    · exact .inr (Opens.mem_iSup.mpr ⟨x, Opens.mem_iSup.mpr
        ⟨hfin.mem_toFinset.mpr hx, hzV x hx⟩⟩)
  have := subsingleton_cohomologyOn_sup_iSup M hU hVaff hVU hfin.toFinset m
  rw [htop] at this
  exact (cohomologyOnTopIso M (m + 2)).symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton

end AlgebraicGeometry.Scheme.Modules
