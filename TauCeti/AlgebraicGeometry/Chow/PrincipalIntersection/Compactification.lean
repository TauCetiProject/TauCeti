/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Basic
public import TauCeti.AlgebraicGeometry.Chow.RatEquivClosure
import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FunctionField
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.GenericFiber

/-!
# Two functions with the same divisor at infinity

Let `X` be a scheme locally of finite type over a field, `π : P ⟶ X` a proper morphism and
`j : A ⟶ P` an immersion, with composite `p : A ⟶ X`. Let `f` and `g` be functions on `A` which
differ by a unit near each point of `P` outside `A`: such a point has a neighbourhood `U` in `P`
with a unit `a` on `U` such that `f = g * a` on `A ∩ U`. The example to have in mind is the affine
line `A = 𝔸¹_X` in the projective line `P` over `X`, with the functions `x - 1` and `x`.

For a cycle `α` on `A`, the cycle `f · α - g · α` is a sum of divisors of rational functions on
closed subvarieties `W` of `A`. The rational function on `W` is `f / g`, where a function that
vanishes on `W` is first replaced by `1`. If neither or both of `f` and `g` vanish on `W`, it is a
unit on the closure of `W` in `P` near the points outside `A`. If exactly one of them vanishes on
`W`, that closure is contained in `A`. So the closures in `P` of these rational equivalences have
the same cycle. Pushing them forward along the proper morphism `π` gives the results:

* `p_* (f · α - g · α)` is rationally equivalent to zero, although `p` need not be proper;
* if `X` is integral, `W` is an integral closed subscheme of `A` that dominates `X`, and `f / g` is
  on `W` the pullback of a rational function `r` on `X`, then `p_* (f · [W] - g · [W])` is the
  multiple `[κ(η_W) : κ(η_X)] • div r`.

## Main results

* `Chow.RatEquivFamily.cycle_closure_eq_map_of_isUnit`: the closure of a rational equivalence given
  by powers of `f / g` has no components outside `A`;
* `Chow.mem_ratEquiv_of_coe_eq_map_principalIntersection_sub`: `p_* (f · α - g · α)` is rationally
  equivalent to zero;
* `Chow.map_principalIntersection_single_sub`: the formula for `p_* (f · [W] - g · [W])`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §1.4 and §1.6.
-/

public section

open AlgebraicGeometry Order CategoryTheory Topology TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {A P X : Scheme.{u}} {j : A ⟶ P} {f g : Γ(A, ⊤)}

/-- An equation `g * a = f` over `j ⁻¹ᵁ U`, pulled back along `i : W ⟶ A` to the function field of
`W`. -/
private lemma germToFunctionField_mul_app {W : Scheme.{u}} [IsIntegral W] (i : W ⟶ A)
    {U : P.Opens} [Nonempty ((i ≫ j) ⁻¹ᵁ U)] {a : Γ(P, U)}
    (h : A.presheaf.map (homOfLE le_top).op g * j.app U a =
      A.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op f) :
    W.germToFunctionField ⊤ (i.appTop g) *
        W.germToFunctionField ((i ≫ j) ⁻¹ᵁ U) ((i ≫ j).app U a) =
      W.germToFunctionField ⊤ (i.appTop f) := by
  have : Nonempty (i ⁻¹ᵁ j ⁻¹ᵁ U) := ‹Nonempty ((i ≫ j) ⁻¹ᵁ U)›
  have hres (s : Γ(A, ⊤)) : W.germToFunctionField (i ⁻¹ᵁ j ⁻¹ᵁ U)
        (i.app (j ⁻¹ᵁ U) (A.presheaf.map (homOfLE le_top).op s)) =
      W.germToFunctionField ⊤ (i.appTop s) := by
    rw [← CommRingCat.comp_apply (A.presheaf.map _), i.naturality, CommRingCat.comp_apply]
    exact TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE le_top) _ _ _
  rw [← hres, ← hres, ← h, map_mul, map_mul]
  -- `(i ≫ j) ⁻¹ᵁ U` is `i ⁻¹ᵁ j ⁻¹ᵁ U` by definition, and `i ≫ j` acts on sections by composition
  -- (`Scheme.Hom.comp_app`); as this open occurs in the types of the sections, `rw` does not apply
  rfl

/-- Let `j : A ⟶ P` be a quasi-compact preimmersion that preserves the dimensions of points, and let
`f` and `g` be functions on `A` that differ by a unit near each point of `P` outside `A`. For a
rational equivalence on `A` whose rational functions are powers of the restrictions of `f / g`, the
cycle of its closure in `P` is the pushforward of its cycle. No condition is needed on a member on
which exactly one of `f` and `g` is zero, since its closure does not leave `A`. -/
lemma RatEquivFamily.cycle_closure_eq_map_of_isUnit [IsPreimmersion j] [QuasiCompact j]
    [IsLocallyNoetherian A] [IsLocallyNoetherian P]
    (hb : ∀ z ∉ Set.range j, ∃ U : P.Opens, z ∈ U ∧ ∃ a : Γ(P, U), IsUnit a ∧
      A.presheaf.map (homOfLE le_top).op g * j.app U a =
        A.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op f)
    {n n' : ℤ} (G : RatEquivFamily A n) (hd : ∀ u, height (j u) = height u + (0 : ℕ))
    (hn : n + (0 : ℕ) = n')
    (hG : ∀ b, ∃ r : (G.W b).functionFieldˣ, ∃ m : ℤ, G.r b = r ^ m ∧
      ((G.W b).germToFunctionField ⊤ ((G.i b).appTop f) ≠ 0 →
        (G.W b).germToFunctionField ⊤ ((G.i b).appTop g) ≠ 0 →
        (G.W b).germToFunctionField ⊤ ((G.i b).appTop g) * r =
          (G.W b).germToFunctionField ⊤ ((G.i b).appTop f)) ∧
      ((G.W b).germToFunctionField ⊤ ((G.i b).appTop f) = 0 →
        (G.W b).germToFunctionField ⊤ ((G.i b).appTop g) = 0 → r = 1)) :
    (G.closure j hd hn).cycle = AlgebraicCycle.map j height height G.cycle := by
  refine G.cycle_closure_eq_map j hd hn fun (b : G.ι) x hx ↦ ?_
  obtain ⟨U, hxU, a, ha, h⟩ := hb x hx
  obtain ⟨r, m, hr, hfg, hfg'⟩ := hG b
  by_cases h0 : (G.W b).germToFunctionField ⊤ ((G.i b).appTop f) = 0 ∧
      (G.W b).germToFunctionField ⊤ ((G.i b).appTop g) = 0
  · refine RatEquivFamily.component_closure_apply_eq_zero j hd hn b hxU isUnit_one ?_
    intro
    rw [hr, hfg' h0.1 h0.2, one_zpow, map_one, map_one, Units.val_one]
  refine RatEquivFamily.component_closure_apply_eq_zero j hd hn b hxU (ha.unit ^ m).isUnit ?_
  intro
  let φ := ((G.W b).germToFunctionField ((G.i b ≫ j) ⁻¹ᵁ U)).hom.comp ((G.i b ≫ j).app U).hom
  have hφ : (G.W b).germToFunctionField ⊤ ((G.i b).appTop g) * φ a =
      (G.W b).germToFunctionField ⊤ ((G.i b).appTop f) := germToFunctionField_mul_app (G.i b) h
  have hg : (G.W b).germToFunctionField ⊤ ((G.i b).appTop g) ≠ 0 := fun hg ↦
    h0 ⟨by rw [← hφ, hg, zero_mul], hg⟩
  have hf := hφ ▸ mul_ne_zero hg (ha.map φ).ne_zero
  have hu : Units.map φ.toMonoidHom ha.unit = r :=
    Units.ext (mul_left_cancel₀ hg (hφ.trans (hfg hf hg).symm))
  -- `φ` is by definition the composite of the two maps in the goal
  exact congrArg Units.val ((map_zpow (Units.map φ.toMonoidHom) ha.unit m).trans (by rw [hu, hr]))

/-- To prove a statement about an immersion `j : A ⟶ P` into a scheme `P` proper over `X`, one may
give `P` and `A` the structures over `k` induced from `X`. Then `P` is locally Noetherian, and `j`
is quasi-compact and preserves heights. -/
private lemma induced_over_of_isImmersion (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsImmersion j] {π : P ⟶ X} [IsProper π]
    [QuasiCompact (j ≫ π)] {Q : Prop}
    (h : ∀ [P.Over (Spec (.of k))] [π.IsOver (Spec (.of k))]
      [LocallyOfFiniteType (P ↘ Spec (.of k))] [A.Over (Spec (.of k))] [j.IsOver (Spec (.of k))]
      [LocallyOfFiniteType (A ↘ Spec (.of k))] [IsLocallyNoetherian P] [QuasiCompact j],
      (∀ u, height (j u) = height u + (0 : ℕ)) → Q) : Q := by
  have : QuasiCompact j := .of_comp j π
  refine π.induced_over (Spec (.of k)) ?_
  intro _ _ _
  refine j.induced_over (Spec (.of k)) ?_
  intro _ _ _
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
  exact h fun u ↦ by simpa using height_apply_of_surjectiveOnStalks k j u

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [IsLocallyNoetherian A] [IsLocallyNoetherian X] [IsImmersion j]
  {π : P ⟶ X} [IsProper π] {p : A ⟶ X} [QuasiCompact p] (hp : j ≫ π = p)
  (hb : ∀ z ∉ Set.range j, ∃ U : P.Opens, z ∈ U ∧ ∃ a : Γ(P, U), IsUnit a ∧
    A.presheaf.map (homOfLE le_top).op g * j.app U a =
      A.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op f)

include hp hb k

/-- **The pushforward of `f · α - g · α` is rationally equivalent to zero** if the functions `f` and
`g` on `A` differ by a unit at infinity: near each point outside `A` of a scheme `P` which contains
`A` as a locally closed subscheme and is proper over `X`. -/
theorem mem_ratEquiv_of_coe_eq_map_principalIntersection_sub {n : ℤ}
    (α : cyclesOfDimension A (n + 1))
    {β : cyclesOfDimension X n} (hβ : (β : AlgebraicCycle X ℤ) =
      AlgebraicCycle.map p height height
        (principalIntersection f (α : AlgebraicCycle A ℤ) - principalIntersection g α)) :
    β ∈ RatEquiv X n := by
  subst hp
  refine induced_over_of_isImmersion k (j := j) (π := π) ?_
  intro _ _ _ _ _ _ _ _ hd
  classical
  -- the rational functions `f / g` on the closures of the points of `α`, with `1` in place of a
  -- function that vanishes on the closure
  obtain ⟨r, hαr, hr⟩ := RatEquivFamily.exists_cycle_ofSupport_eq_principalIntersection_sub α f g
  have hv {h : Γ(A, ⊤)} {v : A} :=
    germToFunctionField_vanishingIdeal_closure_singleton_eq_zero_iff (f := h) (v := v)
  let G := RatEquivFamily.ofSupport α r
  -- by definition, the member of `G` at `v` is the closure of `v`, with the function `r v ^ α(v)`
  have hG := G.cycle_closure_eq_map_of_isUnit hb hd (add_zero n)
    fun (v : (α : AlgebraicCycle A ℤ).support) ↦ ⟨r v, (α : AlgebraicCycle A ℤ) v, rfl,
      fun hf hg ↦ (hr v).1 (not_not.mp (mt hv.mpr hf)) (not_not.mp (mt hv.mpr hg)),
      fun hf hg ↦ (hr v).2 (hv.mp hf) (hv.mp hg)⟩
  let C := G.closure j hd (add_zero n)
  have hC : (⟨C.cycle, C.cycle_mem_cyclesOfDimension k⟩ : cyclesOfDimension P n) ∈ RatEquiv P n :=
    mem_ratEquiv_iff.mpr ⟨C, rfl⟩
  convert cyclesMap_mem_ratEquiv k π hC
  ext1
  rw [hβ, coe_cyclesMap, AlgebraicCycle.map_height_comp k, ← hαr, ← hG]

/-- Let `W` be an integral closed subscheme of `A` that dominates the integral scheme `X`, and
suppose that on `W` the quotient `f / g` is the pullback of a rational function `r` on `X`. If `f`
and `g` differ by a unit at infinity, then the pushforward to `X` of `f · [W] - g · [W]` is the
multiple of `div r` by the residue degree over `X` of the generic point of `W`. -/
theorem map_principalIntersection_single_sub [DecidableEq A]
    [IsIntegral X] {W : Scheme.{u}} [IsIntegral W] (i : W ⟶ A) [IsClosedImmersion i]
    [IsDominant (i ≫ p)] {r : X.functionFieldˣ} (hf : W.germToFunctionField ⊤ (i.appTop f) ≠ 0)
    (hr : W.germToFunctionField ⊤ (i.appTop g) * (i ≫ p).functionFieldMap r =
      W.germToFunctionField ⊤ (i.appTop f)) :
    AlgebraicCycle.map p height height
        (principalIntersection f (Function.locallyFinsuppWithin.single (i (genericPoint W)) 1) -
          principalIntersection g (Function.locallyFinsuppWithin.single (i (genericPoint W)) 1)) =
      p.residueDegree (i (genericPoint W)) • AlgebraicCycle.div r := by
  subst hp
  refine induced_over_of_isImmersion k (j := j) (π := π) ?_
  intro _ _ _ _ _ _ _ _ hd
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian i
  -- `W` is finite-dimensional, being integral and locally of finite type over `k`
  obtain ⟨n, hW⟩ : ∃ n : ℤ, genericPoint W ∈ pointsOfDimension W (n + 1) := by
    refine i.induced_over (Spec (.of k)) ?_
    intro _ _ _
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (height_ne_top k (genericPoint W))
    exact ⟨d - 1, mem_pointsOfDimension.mpr ⟨d, hd.symm, by ring⟩⟩
  let r' : W.functionFieldˣ := Units.map (i ≫ j ≫ π).functionFieldMap.hom.toMonoidHom r
  let G := RatEquivFamily.single i hW r'
  -- by definition, the only member of `G` is `(W, r')`
  have hG := G.cycle_closure_eq_map_of_isUnit hb hd (add_zero n) fun _ ↦
    ⟨r', 1, (zpow_one _).symm, fun _ _ ↦ hr, fun h ↦ (hf h).elim⟩
  -- the closure `ι : V ⟶ P` of `W` in `P`, and its function field
  let q := (i ≫ j).toImage
  let ι := (i ≫ j).imageι
  have : IsDominant ((i ≫ j) ≫ π) := by rwa [Category.assoc]
  have : IsDominant (ι ≫ π) := (i ≫ j).isDominant_imageι_comp π
  have hq : (ι ≫ π).functionFieldMap ≫ q.functionFieldMap = (i ≫ j ≫ π).functionFieldMap :=
    (i ≫ j).functionFieldMap_imageι_comp_toImage π (Category.assoc _ _ _)
  have hC : (G.closure j hd (add_zero n)).cycle = AlgebraicCycle.map ι height height
      (AlgebraicCycle.div (Units.map (ι ≫ π).functionFieldMap.hom.toMonoidHom r)) := by
    have : IsLocallyNoetherian (i ≫ j).image := LocallyOfFiniteType.isLocallyNoetherian ι
    -- the closure of the family with the member `(W, r')` has by definition the single member
    -- `ι : V ⟶ P`, with the rational function that corresponds to `r'`
    refine (RatEquivFamily.cycle_single ι
      ((G.closure j hd (add_zero n)).genericPoint_mem PUnit.unit)
      ((G.closure j hd (add_zero n)).r PUnit.unit)).trans ?_
    congr 2
    ext
    refine q.functionFieldMap.hom.injective
      ((G.functionFieldMap_toImage_r_closure j hd (add_zero n) PUnit.unit).trans ?_)
    exact congr($hq r).symm
  calc
    _ = AlgebraicCycle.map π height height (AlgebraicCycle.map j height height G.cycle) := by
      rw [AlgebraicCycle.map_height_comp k, RatEquivFamily.cycle_single,
        map_div_eq_principalIntersection_sub i r' hf hr]
    _ = AlgebraicCycle.map (ι ≫ π) height height
        (AlgebraicCycle.div (Units.map (ι ≫ π).functionFieldMap.hom.toMonoidHom r)) := by
      rw [← hG, hC, AlgebraicCycle.map_height_comp_of_isClosedImmersion]
    _ = (ι ≫ π).residueDegree (genericPoint _) • AlgebraicCycle.div r := by
      rw [Scheme.Hom.map_height_div_functionFieldMap k, Scheme.Hom.topologicalDegree_toRationalMap,
        Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree]
    _ = _ := by simp only [Scheme.Hom.residueDegree_comp, ι, Scheme.Hom.imageι_genericPoint,
        Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, Scheme.Hom.comp_apply, mul_one]

end TauCeti.AlgebraicGeometry.Chow
