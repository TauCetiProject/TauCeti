/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph

/-!
# Maps injective on one component of a tree of components have no automorphisms

Let `u` be a map out of the normalization of a marked nodal curve whose Serre graph
(`TauCeti.NodalGluing.serreGraph`) is a tree, as for a curve of genus zero with rational
components. Suppose that `u` is injective on one component `i₀` and constant on every other
component, and that every other component carries at least three special points and has no
nontrivial automorphism fixing them. This file proves that the only automorphism of the marked
curve fixing every mark and intertwining `u` is the identity
(`NodalGluing.AuxiliaryAut.eq_one_of_mem_ordered_of_mem_isotropy`).

This is the situation of a genus-zero stable map in a class of a symplectic manifold that is
indecomposable into classes of nonconstant pseudoholomorphic spheres, such as the line class of
complex projective space: one component carries a simple, here injective, sphere and the other
components are contracted, so stability makes each of them carry at least three special points.
For components biholomorphic to the Riemann sphere, three special points already leave no
nontrivial biholomorphism fixing them (`Diffeomorph.fixingSubgroup_eq_bot_of_two_lt_encard`), so
the label-fixing isotropy group is trivial
(`NodalGluing.AuxiliaryAut.ordered_inf_isotropy_eq_bot_of_isTree`), and so is the whole isotropy
group when there are no auxiliary marks (`NodalGluing.AuxiliaryAut.isotropy_eq_bot_of_isTree`).

The proof has three steps.

* **The injective component is fixed.** An automorphism `e` with `u ∘ e = u` carries the component
  `i₀` onto a component on which `u` is not constant, since `u` is injective on `i₀`; this is `i₀`
  itself.
* **Every component and every branch is fixed.** The components carrying a mark are fixed, since
  `e` fixes every mark. A component moved by `e` is therefore not `i₀` and carries no mark, so its
  at least three special points are flag points and it has degree at least three in the Serre
  graph. In a finite tree, an automorphism fixing a vertex and moving only vertices of degree at
  least three is the identity (`TauCeti.SerreGraph.IsTree.eq_one_of_three_le_degree`).
* **Every point is fixed.** On each component, `e` then fixes every special point. On the
  component `i₀` it is the identity because `u` is injective there, and on the other components
  because their automorphisms fixing the special points are trivial.

## Main results

* `NodalGluing.AuxiliaryAut.eq_one_of_mem_ordered_of_mem_isotropy`: on a tree of components, a
  label-fixing automorphism intertwining a map injective on one component and constant on the
  rigid other components is the identity.
* `NodalGluing.AuxiliaryAut.ordered_inf_isotropy_eq_bot_of_isTree`: the same for components
  biholomorphic to the Riemann sphere, the other components carrying at least three special points.
* `NodalGluing.AuxiliaryAut.isotropy_eq_bot_of_isTree`: without auxiliary marks, the isotropy group
  of such a map is trivial.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10, for the
  stable maps in the line class of projective space and the absence of their automorphisms.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  Colloquium Publications 52 (2012), §5.1, for stable maps and their automorphism groups.
* J.-P. Serre, *Trees*, Chapter I, §2.2 and §6.1, for trees and the fixed points of their
  automorphisms.
-/

public noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

namespace NodalGluing

namespace AuxiliaryAut

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {d : FlagPairData ι Flag X} {N R : Type*} {m : Marking d (N ⊕ R)} {Y : Type*}
  {u : (Σ i, X i) → Y} {i₀ : ι}

section Rigid

variable [∀ i, ConnectedSpace (X i)]

/-- An automorphism intertwining a map `u` fixes the component `i₀` on which `u` is injective, when
`u` is constant on every other component. -/
private theorem vertexEquiv_eq_of_mem_isotropy [Nontrivial (X i₀)]
    (hinj : Function.Injective fun x : X i₀ ↦ u ⟨i₀, x⟩)
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩) {e : AuxiliaryAut I n m}
    (hu : e ∈ isotropy I n m u) : e.toIso.vertexEquiv i₀ = i₀ := by
  by_contra hne
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (X i₀)
  refine hxy (hinj ?_)
  dsimp only
  -- Both values of `u` are values on the component `e.toIso.vertexEquiv i₀`, where `u` is constant.
  rw [← mem_isotropy_iff_forall.mp hu ⟨i₀, x⟩, ← mem_isotropy_iff_forall.mp hu ⟨i₀, y⟩]
  have hx := e.toIso.fst_apply ⟨i₀, x⟩
  have hy := e.toIso.fst_apply ⟨i₀, y⟩
  rw [AuxiliaryIso.coe_toIso] at hx hy
  generalize e ⟨i₀, x⟩ = p at hx ⊢
  generalize e ⟨i₀, y⟩ = q at hy ⊢
  obtain ⟨j, z⟩ := p
  obtain ⟨j', z'⟩ := q
  obtain rfl : j = e.toIso.vertexEquiv i₀ := hx
  obtain rfl : j' = e.toIso.vertexEquiv i₀ := hy
  exact hconst _ hne z z'

/-- On a tree of components, a label-fixing automorphism fixing the component `i₀` acts trivially
on the components and on the branches, when every other component carries at least three special
points. -/
private theorem mem_ker_combinatorialAction [Finite ι] (hT : (serreGraph d).IsTree)
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) {e : AuxiliaryAut I n m}
    (he : e ∈ ordered I n m) (h₀ : e.toIso.vertexEquiv i₀ = i₀) :
    (⟨e, he⟩ : ordered I n m) ∈ (combinatorialAction I n m).ker := by
  -- The components carrying a mark are fixed.
  have hmark (l : N ⊕ R) : e.toIso.vertexEquiv (m.point l).1 = (m.point l).1 := by
    rw [← Iso.fst_apply, AuxiliaryIso.coe_toIso, (mem_ordered_iff_forall e).mp he l]
  -- A moved component is not `i₀` and carries no mark, so it has degree at least three.
  have hφ : Aut.toSerreGraphAut I n d e.toIso = 1 := by
    refine hT.eq_one_of_three_le_degree _ (a := i₀) ((Aut.toSerreGraphAut_smul_vertex _ _).trans h₀)
      fun i hi ↦ ?_
    rw [Aut.toSerreGraphAut_smul_vertex] at hi
    have hi₀ : i ≠ i₀ := by
      rintro rfl
      exact hi h₀
    have hm (l : N ⊕ R) : (m.point l).1 ≠ i := by
      rintro rfl
      exact hi (hmark l)
    exact (Order.add_one_le_of_lt (hstab i hi₀)).trans (Marking.encard_specialPoints_le_degree hm)
  -- The vertices and darts of `serreGraph d` are the components and branches, by definition.
  have hV : e.toIso.vertexEquiv = 1 := by
    rw [← Aut.toSerreGraphAut_equivV, hφ, SerreGraph.Aut.one_equivV]
    rfl
  have hB : e.toIso.branchEquiv = 1 := by
    rw [← Aut.toSerreGraphAut_equivE, hφ, SerreGraph.Aut.one_equivE]
    rfl
  rw [MonoidHom.mem_ker, combinatorialAction_apply]
  exact Prod.ext hV hB

/-- **Rigidity of maps injective on one component of a tree of components.** Let the Serre graph
of a marked nodal curve with finitely many components be a tree, and let `u` be injective on the
component `i₀` and constant on every other component. If every other component carries at least
three special points and has no nontrivial diffeomorphism fixing them, then the only automorphism
of the marked curve fixing every mark and intertwining `u` is the identity. -/
theorem eq_one_of_mem_ordered_of_mem_isotropy [Finite ι] (hT : (serreGraph d).IsTree)
    [Nontrivial (X i₀)] (hinj : Function.Injective fun x : X i₀ ↦ u ⟨i₀, x⟩)
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩)
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard)
    (hrigid : ∀ i ≠ i₀, Diffeomorph.fixingSubgroup (I := I) (n := n) (m.specialPoints i) = ⊥)
    {e : AuxiliaryAut I n m} (he : e ∈ ordered I n m) (hu : e ∈ isotropy I n m u) : e = 1 := by
  have hker := mem_ker_combinatorialAction hT hstab he
    (vertexEquiv_eq_of_mem_isotropy hinj hconst hu)
  -- On each component, `e` is the restriction `ψ`, which fixes the special points.
  refine AuxiliaryIso.ext fun ⟨i, x⟩ ↦ ?_
  rw [one_apply, ← mk_kernelComponent_apply ⟨⟨e, he⟩, hker⟩]
  by_cases hi : i = i₀
  · subst hi
    have hux : u ⟨i, (kernelComponent I n m ⟨⟨e, he⟩, hker⟩ i : X i ≃ₘ^n⟮I, I⟯ X i) x⟩ =
        u ⟨i, x⟩ := by
      rw [mk_kernelComponent_apply]
      exact mem_isotropy_iff_forall.mp hu _
    rw [hinj hux]
  · have hψ : (kernelComponent I n m ⟨⟨e, he⟩, hker⟩ i : X i ≃ₘ^n⟮I, I⟯ X i) ∈
        (⊥ : Subgroup (X i ≃ₘ^n⟮I, I⟯ X i)) :=
      hrigid i hi ▸ (kernelComponent I n m ⟨⟨e, he⟩, hker⟩ i).property
    rw [Subgroup.mem_bot.mp hψ, Diffeomorph.one_apply]

end Rigid

/-! ### Components biholomorphic to the Riemann sphere -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {n : ℕ∞ω} {ι Flag : Type*} {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] {d : FlagPairData ι Flag X}
  {N R : Type*} {m : Marking d (N ⊕ R)} {Y : Type*} {u : (Σ i, X i) → Y} {i₀ : ι}

/-- **Trees of rational components.** Let a marked nodal curve have finitely many components, each
biholomorphic to the Riemann sphere, and a tree as Serre graph. A map injective on the component
`i₀` and constant on every other component, each of which carries at least three special points,
has no nontrivial automorphism fixing every mark. -/
theorem ordered_inf_isotropy_eq_bot_of_isTree [Finite ι] (hn : n ≠ 0)
    (φ : ∀ i, X i ≃ₘ^n⟮I, 𝓘(ℂ)⟯ OnePoint ℂ) (hT : (serreGraph d).IsTree)
    (hinj : Function.Injective fun x : X i₀ ↦ u ⟨i₀, x⟩)
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩)
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) :
    ordered I n m ⊓ isotropy I n m u = ⊥ := by
  have (i : ι) : ConnectedSpace (X i) :=
    (φ i).symm.surjective.connectedSpace (φ i).symm.continuous
  have : Nontrivial (X i₀) := (φ i₀).surjective.nontrivial
  refine (Subgroup.eq_bot_iff_forall _).mpr fun e he ↦ ?_
  exact eq_one_of_mem_ordered_of_mem_isotropy hT hinj hconst hstab
    (fun i hi ↦ (φ i).fixingSubgroup_eq_bot_of_two_lt_encard hn (hstab i hi)) he.1 he.2

/-- **Trees of rational components without auxiliary marks.** Under the hypotheses of
`NodalGluing.AuxiliaryAut.ordered_inf_isotropy_eq_bot_of_isTree`, if there are no auxiliary marks,
then the isotropy group of the map is trivial. -/
theorem isotropy_eq_bot_of_isTree [Finite ι] [IsEmpty R] (hn : n ≠ 0)
    (φ : ∀ i, X i ≃ₘ^n⟮I, 𝓘(ℂ)⟯ OnePoint ℂ) (hT : (serreGraph d).IsTree)
    (hinj : Function.Injective fun x : X i₀ ↦ u ⟨i₀, x⟩)
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩)
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) : isotropy I n m u = ⊥ := by
  have hord : ordered I n m = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun e ↦ (mem_ordered_iff e).mpr (Subsingleton.elim _ _)
  simpa [hord] using ordered_inf_isotropy_eq_bot_of_isTree hn φ hT hinj hconst hstab

end AuxiliaryAut

end NodalGluing

end TauCeti
