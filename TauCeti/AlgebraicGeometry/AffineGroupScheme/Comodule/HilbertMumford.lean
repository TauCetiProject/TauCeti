/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HilbertMumford
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Closed orbits and limits along cocharacters

Let an affine group scheme `G` act on an affine scheme `Spec A`, both of finite type over an
algebraically closed field, and let `D(X) → G` have a Cartan decomposition, for example a torus of
`G`. This file proves that the orbit of a rational point `x` of `Spec A` is closed if and only if
each limit of `x` along a cocharacter of `G` is in the orbit of `x`.

If the orbit is not closed, then its closure contains a closed orbit, and the Hilbert–Mumford
criterion gives a cocharacter that moves `x` into this closed orbit. The criterion needs a finitely
generated character group, so it is applied to the diagonalizable group from
`BialgHom.HasCartanDecomposition.exists_subgroup_fg`.

## Main results

* `TauCeti.ComoduleAlgebra.isClosed_orbit_iff_forall_isCocharacterLimit`: the characterization of
  closed orbits by limits along cocharacters.
* `BialgHom.IsCocharacterLimit.exists_pointAct_eq_of_isClosed_orbit`: a closed orbit contains
  its limits, without a Cartan decomposition.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 2, §1.
* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), 299–316.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open WithConv
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u v

namespace TauCeti.ComoduleAlgebra

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] specModObj

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [ComoduleAlgebra k H A] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]} {q : A →ₐ[k] k}
  [IsAlgClosed k] [Algebra.FiniteType k H]

/-- **A closed orbit contains its limits.** Let `G = Spec H`, of finite type over an algebraically
closed field, act on `Spec A`. If the orbit of a rational point is closed, then each limit of the
point along a cocharacter of `G` is a translate of the point. -/
theorem _root_.BialgHom.IsCocharacterLimit.exists_pointAct_eq_of_isClosed_orbit
    {l : H →ₐc[k] LaurentPolynomial k} {r : A →ₐ[k] k} (hr : l.IsCocharacterLimit q r)
    (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op)
    (hx : IsClosed (SchemeAction.orbit 𝐆[k, H] x)) :
    ∃ g : WithConv (H →ₐ[k] k), q.pointAct g = r := by
  have : LocallyOfFiniteType 𝐆[k, H].hom :=
    (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec k (.of k H)).mp ‹_›
  have hy := r.toUnit_comp_toSection
  rw [← exists_smul_eq_iff_exists_pointAct_eq hq hy, ← SchemeAction.left_apply_mem_orbit_iff
    𝐆[k, H] x r.toSection ((toUnit 𝐗[k, k]).left (IsLocalRing.closedPoint k)), ← hx.closure_eq,
    ← SchemeAction.orbitClosure_def, left_apply_mem_orbitClosure_iff_ker_le hq hy]
  exact hr.ker_orbitAlgHom_le

variable [Algebra.FiniteType k A]
  {X : Type v} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}

/-- **Closed orbits and limits along cocharacters.** Let `G = Spec H` act on `Spec A`, both of
finite type over an algebraically closed field, and let `D(X) → G` have a Cartan decomposition, for
example the diagonal torus of `GLₙ`. The orbit of a rational point is closed if and only if it
contains each limit of the point along a cocharacter of `G`. -/
theorem isClosed_orbit_iff_forall_isCocharacterLimit (hπ : π.HasCartanDecomposition)
    (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op) :
    IsClosed (SchemeAction.orbit 𝐆[k, H] x) ↔
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (r : A →ₐ[k] k), l.IsCocharacterLimit q r →
        ∃ g : WithConv (H →ₐ[k] k), q.pointAct g = r := by
  refine ⟨fun hx l r hr ↦ hr.exists_pointAct_eq_of_isClosed_orbit hq hx, fun h ↦ ?_⟩
  obtain ⟨Y, π, hY, -, hπ⟩ := hπ.exists_subgroup_fg
  let a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    (toUnit 𝐗[k, k]).left (IsLocalRing.closedPoint k)
  have : LocallyOfFiniteType 𝐆[k, H].hom :=
    (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec k (.of k H)).mp ‹_›
  obtain ⟨y, hy, hyx⟩ := SchemeAction.exists_isClosed_orbit_subset_orbitClosure 𝐆[k, H] x
  obtain ⟨r, rfl⟩ := AlgHom.toSection_bijective.2 y
  have hr := r.toUnit_comp_toSection
  have hker := (left_apply_mem_orbitClosure_iff_ker_le hq hr a).mp
    (hyx (SchemeAction.left_apply_mem_orbit 𝐆[k, H] r.toSection a))
  have hr' : RingHom.ker (orbitAlgHom H r : A →+* H) ≤ RingHom.ker (r : A →+* k) :=
    (left_apply_mem_orbitClosure_iff_ker_le hr hr a).mp
      (SchemeAction.orbit_subset_orbitClosure 𝐆[k, H] r.toSection
        (SchemeAction.left_apply_mem_orbit _ r.toSection a))
  -- The criterion gives a limit `z` of `x` in the closed orbit of the section of `r`.
  obtain ⟨ψ, g, s, hs, hsJ⟩ := (exists_isCocharacterLimit_iff_sup_ker_ne_top hπ
    (fun _ ↦ (orbitAlgHom H r).coact_mem_map_includeLeft_ker (coact_orbitAlgHom r)) q).mpr
      fun htop ↦ RingHom.ker_ne_top (r : A →+* k) (top_le_iff.mp (htop ▸ sup_le hr' hker))
  let z := s.toSection
  have hz : toUnit 𝐗[k, k] ≫ z = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom s).op :=
    s.toUnit_comp_toSection
  have hzx : z.left a ∈ SchemeAction.orbit 𝐆[k, H] x := by
    rw [SchemeAction.left_apply_mem_orbit_iff, exists_smul_eq_iff_exists_pointAct_eq hq hz]
    exact h _ s hs
  have hzy : z.left a ∈ SchemeAction.orbit 𝐆[k, H] r.toSection := by
    rw [← hy.closure_eq, ← SchemeAction.orbitClosure_def,
      left_apply_mem_orbitClosure_iff_ker_le hr hz]
    exact hsJ
  rwa [SchemeAction.orbit_eq_orbit_of_nonempty_inter 𝐆[k, H] x r.toSection ⟨_, hzx, hzy⟩]

end TauCeti.ComoduleAlgebra
