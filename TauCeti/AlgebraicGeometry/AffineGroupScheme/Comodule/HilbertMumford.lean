/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HilbertMumford
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Closed orbits and limits along cocharacters

Let an affine group scheme `G` act on an affine scheme `X`, both of finite type over an
algebraically closed field, and let `G` have a Cartan decomposition for a torus. This file proves
that the orbit of a rational point `x` of `X` is closed if and only if each limit of `x` along a
cocharacter of `G` is in the orbit of `x`.

If the orbit is not closed, then its closure contains a closed orbit, and the Hilbert–Mumford
criterion gives a cocharacter that moves `x` into this closed orbit.

## Main results

* `TauCeti.ComoduleAlgebra.isClosed_orbit_iff_forall_isCocharacterLimit`: the characterization of
  closed orbits by limits along cocharacters.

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
  [ComoduleAlgebra k H A] {x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]} {q r : A →ₐ[k] k}

/-- Let the rational points `x` and `y` correspond to `q` and `r`. Then `y` is in the closure of the
orbit of `x` if and only if `r` vanishes on the functions that vanish on the orbit. -/
theorem left_apply_mem_orbitClosure_iff_ker_le
    (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op)
    (hr : toUnit 𝐗[k, k] ≫ y = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom r).op)
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    y.left a ∈ SchemeAction.orbitClosure 𝐆[k, H] x ↔
      RingHom.ker (orbitAlgHom H q : A →+* H) ≤ RingHom.ker (r : A →+* k) := by
  have ha : y.left a = PrimeSpectrum.comap (r : A →+* k) (IsLocalRing.closedPoint k) := by
    obtain rfl : (toUnit 𝐗[k, k]).left (IsLocalRing.closedPoint k) = a :=
      Subsingleton.elim (α := Spec (.of k)) _ _
    exact congrArg (fun f ↦ f.left (IsLocalRing.closedPoint k)) hr
  rw [orbitClosure_eq_zeroLocus_ker_orbitAlgHom hq, ha]
  refine (PrimeSpectrum.mem_zeroLocus _ _).trans ?_
  rw [SetLike.coe_subset_coe, PrimeSpectrum.comap_asIdeal,
    Ideal.eq_bot_of_prime (IsLocalRing.closedPoint k).asIdeal, ← RingHom.ker_eq_comap_bot]

/-- Let the rational points `x` and `y` correspond to `q` and `r`. Then `y` is a translate of `x` if
and only if `r` is a translate of `q`. -/
theorem exists_smul_eq_iff_exists_pointAct_eq
    (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op)
    (hr : toUnit 𝐗[k, k] ≫ y = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom r).op) :
    (∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐆[k, H], g • x = y) ↔
      ∃ g : WithConv (H →ₐ[k] k), q.pointAct g = r := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := exists_toUnit_comp_eq_algSpec_map k g
    exact ⟨_, (smul_eq_iff_pointAct_inv_eq hq hr hu).mp hg⟩
  · obtain ⟨g, hg, -⟩ := existsUnique_toUnit_comp_eq_algSpec_map k (CommAlgCat.ofHom u⁻¹.ofConv)
    exact ⟨g, (smul_eq_iff_pointAct_inv_eq hq hr hg).mpr (by rwa [toConv_ofConv, inv_inv])⟩

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k A]
  {X : Type v} [CommGroup X] [Module.Free ℤ (Additive X)] {π : H →ₐc[k] MonoidAlgebra k X}

/-- **Closed orbits and limits along cocharacters.** Let `G = Spec H` act on `X = Spec A`, both of
finite type over an algebraically closed field, and let a torus of `G` have a Cartan decomposition.
The orbit of a rational point is closed if and only if it contains each limit of the point along a
cocharacter of `G`. -/
theorem isClosed_orbit_iff_forall_isCocharacterLimit (hπ : π.HasCartanDecomposition)
    (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op) :
    IsClosed (SchemeAction.orbit 𝐆[k, H] x) ↔
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (r : A →ₐ[k] k), IsCocharacterLimit l q r →
        ∃ g : WithConv (H →ₐ[k] k), q.pointAct g = r := by
  let a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    (toUnit 𝐗[k, k]).left (IsLocalRing.closedPoint k)
  have : LocallyOfFiniteType 𝐆[k, H].hom :=
    (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec k (.of k H)).mp ‹_›
  constructor
  · intro hx l r hr
    obtain ⟨y, hy, -⟩ := existsUnique_toUnit_comp_eq_algSpec_map k (CommAlgCat.ofHom r)
    rw [← exists_smul_eq_iff_exists_pointAct_eq hq hy, ← SchemeAction.left_apply_mem_orbit_iff
      𝐆[k, H] x y a, ← hx.closure_eq, ← SchemeAction.orbitClosure_def,
      left_apply_mem_orbitClosure_iff_ker_le hq hy]
    exact hr.ker_orbitAlgHom_le
  · intro h
    obtain ⟨y, hy, hyx⟩ := SchemeAction.exists_isClosed_orbit_subset_orbitClosure 𝐆[k, H] x
    obtain ⟨r, hr⟩ := exists_toUnit_comp_eq_algSpec_map k y
    have hker := (left_apply_mem_orbitClosure_iff_ker_le hq hr a).mp
      (hyx (SchemeAction.left_apply_mem_orbit 𝐆[k, H] y a))
    have hr' : RingHom.ker (orbitAlgHom H r : A →+* H) ≤ RingHom.ker (r : A →+* k) :=
      (left_apply_mem_orbitClosure_iff_ker_le hr hr a).mp
        (SchemeAction.orbit_subset_orbitClosure 𝐆[k, H] y (SchemeAction.left_apply_mem_orbit _ y a))
    -- The criterion gives a limit `z` of `x` in the closed orbit of `y`.
    obtain ⟨ψ, g, s, hs, hsJ⟩ := (exists_isCocharacterLimit_iff_sup_ker_ne_top hπ
      (fun _ ↦ coact_mem_map_includeLeft_ker (orbitAlgHom H r) (coact_orbitAlgHom r)) q).mpr
        fun htop ↦ RingHom.ker_ne_top (r : A →+* k) (top_le_iff.mp (htop ▸ sup_le hr' hker))
    obtain ⟨z, hz, -⟩ := existsUnique_toUnit_comp_eq_algSpec_map k (CommAlgCat.ofHom s)
    have hzx : z.left a ∈ SchemeAction.orbit 𝐆[k, H] x := by
      rw [SchemeAction.left_apply_mem_orbit_iff, exists_smul_eq_iff_exists_pointAct_eq hq hz]
      exact h _ s hs
    have hzy : z.left a ∈ SchemeAction.orbit 𝐆[k, H] y := by
      rw [← hy.closure_eq, ← SchemeAction.orbitClosure_def,
        left_apply_mem_orbitClosure_iff_ker_le hr hz]
      exact hsJ
    rwa [SchemeAction.orbit_eq_orbit_of_nonempty_inter 𝐆[k, H] x y ⟨_, hzx, hzy⟩]

end TauCeti.ComoduleAlgebra
