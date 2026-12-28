/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Dimension
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer.Points

/-!
# Extremal points and the one-entry extension

Let a group scheme `G` of finite type over an algebraically closed field act on a family of schemes
`Z i` of finite type, with a rational point `z i` on each. This file finds a member `i` such that
each compatible member `j` extends `z i` in exactly one way: if `p : Z j ⟶ Z i` is equivariant and
`z i` lies in the closure of the orbit of the image of `z j`, then exactly one point of the orbit
of `z j` lies above `z i`.

In the reconstruction of a homomorphism `Γ → H(k)` from a pseudocharacter, `G` acts on the powers of
`H` by simultaneous conjugation, `z δ` is a tuple with closed orbit for each finite tuple `δ` in
`Γ`, and `p` forgets the last entry. The unique extension of an extremal tuple by one entry is then
the value of the homomorphism.

The extremal member has an orbit of the largest dimension and, among these, a stabilizer that is
minimal as a closed subset of `G`.
The classical argument uses the dimension and the number of components of the stabilizer. Here the
stabilizers are closed subsets of a Noetherian space, so a minimal one exists for the inclusion,
and components are not necessary.

## Main results

* `TauCeti.SchemeAction.exists_forall_existsUnique_comp_eq`: the unique extension of an extremal
  member.
* `TauCeti.SchemeAction.isClosed_orbit_of_topologicalKrullDim_orbit_le`: a point `y` has a closed
  orbit if its image `x` under an equivariant morphism has a closed orbit and the orbit of `y` has
  at most the dimension of the orbit of `x`.
* `TauCeti.SchemeAction.isClosed_orbit_of_forall_smul_eq`: the same conclusion if each rational
  point of `G` that fixes `x` also fixes `y`.
* `TauCeti.SchemeAction.exists_smul_eq_of_topologicalKrullDim_orbit_le`: if `y'` satisfies these
  conditions and `y` lies in the closure of its orbit, then `y'` is a translate of `y`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. **31** (2018), Proposition 11.7.
* J. Quast, *Deformations of G-valued pseudocharacters*, Theorem 3.7, Claim A.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Topology

namespace TauCeti.SchemeAction

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k] (G : Over (Spec (.of k))) [GrpObj G]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left]

section Equivariant

variable {X Y : Over (Spec (.of k))} [ModObj G X] [ModObj G Y] [LocallyOfFiniteType X.hom]
  [CompactSpace X.left] (p : Y ⟶ X) [IsModHom G p]

section Closed

variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]

/-- Let the image of `y` under an equivariant morphism have a closed orbit. If the orbit of `y` has
at most the dimension of the orbit of the image, then the orbit of `y` is closed. -/
theorem isClosed_orbit_of_topologicalKrullDim_orbit_le (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hc : IsClosed (orbit G (y ≫ p)))
    (hdim : topologicalKrullDim (orbit G y) ≤ topologicalKrullDim (orbit G (y ≫ p))) :
    IsClosed (orbit G y) := by
  refine isClosed_orbit_of_forall_mem_orbitClosure G y fun w a hwy ↦ ?_
  -- The image of a point `w` of the orbit closure stays in the closed orbit of the image of `y`.
  have hwp : (w ≫ p).left a ∈ orbit G (y ≫ p) := by
    rw [orbitClosure_def] at hwy
    rw [← hc.closure_eq, ← image_orbit]
    exact image_closure_subset_closure_image p.left.continuous ⟨_, hwy, rfl⟩
  obtain ⟨g, hg⟩ := (left_apply_mem_orbit_iff G (y ≫ p) (w ≫ p) a).mp hwp
  have h₂ := topologicalKrullDim_orbit_comp_le G p w
  rw [← hg, orbit_smul] at h₂
  exact hdim.trans h₂

/-- Let the image of `y` under an equivariant morphism have a closed orbit. If each rational point
of `G` that fixes the image also fixes `y`, then the orbit of `y` is closed. -/
theorem isClosed_orbit_of_forall_smul_eq (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hc : IsClosed (orbit G (y ≫ p)))
    (h : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • (y ≫ p) = y ≫ p → g • y = y) :
    IsClosed (orbit G y) :=
  isClosed_orbit_of_topologicalKrullDim_orbit_le G p y hc
    (topologicalKrullDim_orbit_le_of_forall_smul_eq G (y ≫ p) y h)

/-- **A point in the orbit closure of `y'` lies in the orbit of `y'`** under two conditions. Let
the image of `y'` under an equivariant morphism have a closed orbit, and let the orbit of `y'` have
at most the dimension of the orbit of this image. If `y` lies in the closure of the orbit of `y'`,
then `y'` is a translate of `y`. -/
theorem exists_smul_eq_of_topologicalKrullDim_orbit_le (y y' : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    {a : (𝟙_ (Over (Spec (.of k)))).left} (hc : IsClosed (orbit G (y' ≫ p)))
    (hdim : topologicalKrullDim (orbit G y') ≤ topologicalKrullDim (orbit G (y' ≫ p)))
    (hy : y.left a ∈ orbitClosure G y') :
    ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • y = y' := by
  rw [orbitClosure_def,
    (isClosed_orbit_of_topologicalKrullDim_orbit_le G p y' hc hdim).closure_eq] at hy
  obtain ⟨g, hg⟩ := (left_apply_mem_orbit_iff G y' y a).mp hy
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

end Closed

/-- Let `x` lie in the closure of the orbit of the image of `y`, let the orbit of `x` have at least
the dimension of the orbit of this image, and let each rational point of `G` that fixes `x` also fix
each translate of `y` above `x`. Then exactly one translate of `y` lies above `x`. -/
theorem existsUnique_comp_eq_and_smul_eq (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) {a : (𝟙_ (Over (Spec (.of k)))).left}
    (hx : x.left a ∈ orbitClosure G (y ≫ p))
    (hdim : topologicalKrullDim (orbit G (y ≫ p)) ≤ topologicalKrullDim (orbit G x))
    (hstab : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, (g • y) ≫ p = x →
      ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G, h • x = x → h • g • y = g • y) :
    ∃! w : 𝟙_ (Over (Spec (.of k))) ⟶ Y, w ≫ p = x ∧
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • y = w := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_mem_orbitClosure G x (y ≫ p) hx hdim
  rw [← IsModHom.map_smul] at hg
  refine ⟨g • y, ⟨hg, g, rfl⟩, ?_⟩
  rintro _ ⟨hw, g', rfl⟩
  have hfix : (g' * g⁻¹) • x = x :=
    calc (g' * g⁻¹) • x = (g' * g⁻¹) • ((g • y) ≫ p) := by rw [hg]
      _ = (g' • y) ≫ p := by rw [← IsModHom.map_smul, smul_smul, inv_mul_cancel_right]
      _ = x := hw
  calc g' • y = (g' * g⁻¹) • g • y := by rw [smul_smul, inv_mul_cancel_right]
    _ = g • y := hstab g hg _ hfix

end Equivariant

section Family

variable {I : Type v} [Nonempty I] (Z : I → Over (Spec (.of k))) [∀ i, ModObj G (Z i)]
  [∀ i, LocallyOfFiniteType (Z i).hom] [∀ i, CompactSpace (Z i).left]
  (z : ∀ i, 𝟙_ (Over (Spec (.of k))) ⟶ Z i)

/-- A family of rational points on schemes with an action of `G` has a member whose orbit has the
largest dimension and whose stabilizer is minimal, as a closed subset of `G`, among the stabilizers
of the members. -/
theorem exists_topologicalKrullDim_orbit_le_and_forall_smul_eq :
    ∃ i, (∀ j, topologicalKrullDim (orbit G (z j)) ≤ topologicalKrullDim (orbit G (z i))) ∧
      ∀ j, (∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • z j = z j → g • z i = z i) →
        ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • z i = z i → g • z j = z j := by
  have (i : I) : IsClosedImmersion (z i).left := isClosedImmersion_section (z i)
  let s (i : I) : TopologicalSpace.Closeds G.left :=
    ⟨_, (stabilizer.incl G (z i)).left.isClosedEmbedding.isClosed_range⟩
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsNoetherian G.left := {}
  obtain ⟨i, hi⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : I ↦ True)
    (fun i ↦ toLex (topologicalKrullDim (s i), s i)) ⟨Classical.arbitrary I, trivial⟩
  have hdim (j : I) : topologicalKrullDim (s i) ≤ topologicalKrullDim (s j) := by
    by_contra! h
    exact hi.not_lt trivial (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  refine ⟨i, fun j ↦ topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le G _ _
    (hdim j), fun j hj ↦ ?_⟩
  rw [← range_stabilizer_incl_subset_iff] at hj ⊢
  have heq : topologicalKrullDim (s j) = topologicalKrullDim (s i) :=
    ((IsEmbedding.inclusion hj).isInducing.topologicalKrullDim_le).antisymm (hdim j)
  rcases Prod.Lex.toLex_le_toLex.mp (hi.2 trivial (Prod.Lex.toLex_le_toLex.mpr (.inr ⟨heq, hj⟩)))
    with h | h
  · exact absurd heq h.ne'
  · exact h.2

/-- **One-entry extension.** A family of rational points on schemes with an action of `G` has a
member `i` with this property: for each member `j` and each equivariant `p : Z j ⟶ Z i` such that
`z i` lies in the closure of the orbit of the image of `z j`, exactly one translate of `z j` lies
above `z i`, and each rational point of `G` that fixes `z i` also fixes it. -/
theorem exists_forall_existsUnique_comp_eq :
    ∃ i, ∀ (j : I) (p : Z j ⟶ Z i) [IsModHom G p] (a : (𝟙_ (Over (Spec (.of k)))).left),
      (z i).left a ∈ orbitClosure G (z j ≫ p) →
        (∃! w : 𝟙_ (Over (Spec (.of k))) ⟶ Z j, w ≫ p = z i ∧
            ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • z j = w) ∧
          ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, (g • z j) ≫ p = z i →
            ∀ f : 𝟙_ (Over (Spec (.of k))) ⟶ G, f • z i = z i → f • g • z j = g • z j := by
  -- The extremal member is taken in the family of all translates.
  obtain ⟨⟨i, h⟩, hdim, hmin⟩ := exists_topologicalKrullDim_orbit_le_and_forall_smul_eq G
    (fun c : I × (𝟙_ (Over (Spec (.of k))) ⟶ G) ↦ Z c.1) (fun c ↦ c.2 • z c.1)
  refine ⟨i, fun j p _ a ha ↦ ?_⟩
  have hstab (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hg : (g • z j) ≫ p = z i)
      (f : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hf : f • z i = z i) :
      f • g • z j = g • z j := by
    -- Minimality applies to the translate `h * g` of `z j`, which lies above `h • z i`.
    have habove : ((h * g) • z j) ≫ p = h • z i := by rw [mul_smul, IsModHom.map_smul, hg]
    have hconj : (h * f * h⁻¹) • h • z i = h • z i :=
      calc (h * f * h⁻¹) • h • z i = h • f • z i := by
            rw [smul_smul, inv_mul_cancel_right, mul_smul]
        _ = h • z i := by rw [hf]
    have h₁ : (h * f * h⁻¹) • (h * g) • z j = (h * g) • z j :=
      hmin (j, h * g) (fun f' (hf' : f' • (h * g) • z j = (h * g) • z j) ↦
        calc f' • h • z i = (f' • (h * g) • z j) ≫ p := by rw [IsModHom.map_smul, habove]
          _ = h • z i := by rw [hf', habove]) _ hconj
    refine smul_left_cancel h ?_
    calc h • f • g • z j = (h * f * h⁻¹) • (h * g) • z j := by
          simp only [mul_smul, inv_smul_smul]
      _ = (h * g) • z j := h₁
      _ = h • g • z j := mul_smul _ _ _
  have h₁ : topologicalKrullDim (orbit G ((1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) • z j)) ≤
      topologicalKrullDim (orbit G (h • z i)) := hdim (j, 1)
  rw [orbit_smul, orbit_smul] at h₁
  exact ⟨existsUnique_comp_eq_and_smul_eq G p (z i) (z j) ha
    ((topologicalKrullDim_orbit_comp_le G p (z j)).trans h₁) hstab, hstab⟩

end Family

end TauCeti.SchemeAction
