/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.Quotient.ComoduleAlgebra
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Closed orbits and the points of the affine quotient

Let `G = Spec H` be a geometrically reductive affine group scheme over a field `k`, and let it act
on an affine scheme `X = Spec A`. This file describes the points of the affine quotient
`X // G = Spec A^{co H}` by orbits. Two rational points of `X` have the same image in `X // G`
exactly when their orbit closures meet. If `k` is algebraically closed and `G` and `X` are of
finite type, each closed point of `X // G` is the image of exactly one closed orbit. The schemes
`G` and `X` can be nonreduced and reducible.

The action is `TauCeti.ComoduleAlgebra.specModObj`, the left action `g • x = x · g⁻¹` of the right
coaction, and the orbits are the geometric orbits `TauCeti.SchemeAction.orbit`.

The orbit closure of `x` is the zero locus of the kernel of its orbit map
`TauCeti.ComoduleAlgebra.orbitAlgHom : A → H`
(`TauCeti.ComoduleAlgebra.orbitClosure_eq_zeroLocus_ker_orbitAlgHom`). This kernel is a stable
ideal, so disjoint orbit closures have disjoint images
(`TauCeti.Bialgebra.IsGeometricallyReductive.disjoint_image_comap_zeroLocus`). A fibre over
a closed point is closed and stable, so it contains a closed orbit
(`TauCeti.SchemeAction.exists_isClosed_orbit_subset_of_isClosed`).

## Main results

In the namespace `TauCeti.ComoduleAlgebra.AffineQuotient`:

* `orbitClosure_subset_preimage_projection`: an orbit closure lies in one fibre.
* `projection_eq_iff_nonempty_orbitClosure_inter_of_isGeometricallyReductive`: two rational
  points have the same image exactly when their orbit closures meet.
* `existsUnique_isClosed_orbit_subset_preimage_projection_of_isGeometricallyReductive`: the
  fibre over a closed point contains exactly one closed orbit.
* `orbit_subset_orbitClosure_of_nonempty_inter`: an orbit meeting another orbit closure lies in it.
* `orbit_subset_orbitClosure_of_isGeometricallyReductive_of_isClosed_of_projection_eq`: a closed
  orbit lies in each orbit closure in its fibre even when `X` is not of finite type.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2, Theorem 1.1 and Corollary 1.2.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3, Proposition 3.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra.AffineQuotient

universe u

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] specModObj

section Field

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- The orbit closure of a rational point `x` lies in the fibre of `X ⟶ X // G` through `x`. -/
theorem orbitClosure_subset_preimage_projection
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A])
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    SchemeAction.orbitClosure 𝐆[k, H] x ⊆
      projection k H A ⁻¹' {projection k H A (x.left a)} := by
  rw [SchemeAction.orbitClosure_def]
  refine closure_minimal ?_ ((isClosed_singleton_projection x a).preimage
    (projection k H A).continuous)
  intro p hp
  obtain ⟨g, rfl⟩ := (SchemeAction.mem_orbit _ _ _).1 hp
  have h : orbitMap 𝐆[k, H] x = 𝟙 𝐆[k, H] • (toUnit 𝐆[k, H] ≫ x) := by
    rw [← comp_orbitMap, Category.id_comp]
  have hg : projection k H A ((orbitMap 𝐆[k, H] x).left g) = projection k H A (x.left a) := by
    rw [h, projection_smul_left_apply, Over.comp_left, Scheme.Hom.comp_apply]
    exact congrArg (fun b ↦ projection k H A (x.left b)) (Subsingleton.elim _ _)
  exact hg

/-- **Points of the affine quotient and orbit closures.** For a geometrically reductive group over a
field, two rational points of `X` have the same image in `X // G` exactly when their orbit closures
meet. -/
theorem projection_eq_iff_nonempty_orbitClosure_inter_of_isGeometricallyReductive
    (hH : Bialgebra.IsGeometricallyReductive k H)
    (x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A])
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    projection k H A (x.left a) = projection k H A (y.left a) ↔
      (SchemeAction.orbitClosure 𝐆[k, H] x ∩ SchemeAction.orbitClosure 𝐆[k, H] y).Nonempty := by
  constructor
  · intro h
    by_contra hne
    -- The algebra maps `A → k` of the two rational points.
    obtain ⟨q, rfl⟩ := AlgHom.toSection_bijective.2 x
    obtain ⟨r, rfl⟩ := AlgHom.toSection_bijective.2 y
    have hxI := orbitClosure_eq_zeroLocus_ker_orbitAlgHom (H := H) q.toUnit_comp_toSection
    have hyJ := orbitClosure_eq_zeroLocus_ker_orbitAlgHom (H := H) r.toUnit_comp_toSection
    have hx := SchemeAction.orbit_subset_orbitClosure 𝐆[k, H] q.toSection
      (SchemeAction.left_apply_mem_orbit 𝐆[k, H] q.toSection a)
    have hy := SchemeAction.orbit_subset_orbitClosure 𝐆[k, H] r.toSection
      (SchemeAction.left_apply_mem_orbit 𝐆[k, H] r.toSection a)
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, hxI, hyJ] at hne
    rw [hxI] at hx
    rw [hyJ] at hy
    rw [projection_def] at h
    exact (hH.disjoint_image_comap_zeroLocus
      (fun _ ↦ coact_mem_map_includeLeft_ker (orbitAlgHom H q) (coact_orbitAlgHom q))
      (fun _ ↦ coact_mem_map_includeLeft_ker (orbitAlgHom H r) (coact_orbitAlgHom r)) hne).ne_of_mem
      (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy) h
  · rintro ⟨p, hpx, hpy⟩
    exact (orbitClosure_subset_preimage_projection x a hpx).symm.trans
      (orbitClosure_subset_preimage_projection y a hpy)

/-- Two closed orbits in the same fibre of `X ⟶ X // G` are equal. -/
theorem orbit_eq_orbit_of_isGeometricallyReductive_of_isClosed_of_projection_eq
    (hH : Bialgebra.IsGeometricallyReductive k H)
    {x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (hx : IsClosed (SchemeAction.orbit 𝐆[k, H] x)) (hy : IsClosed (SchemeAction.orbit 𝐆[k, H] y))
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
    (h : projection k H A (x.left a) = projection k H A (y.left a)) :
    SchemeAction.orbit 𝐆[k, H] x = SchemeAction.orbit 𝐆[k, H] y := by
  rw [projection_eq_iff_nonempty_orbitClosure_inter_of_isGeometricallyReductive hH,
    SchemeAction.orbitClosure_def, SchemeAction.orbitClosure_def, hx.closure_eq, hy.closure_eq] at h
  exact SchemeAction.orbit_eq_orbit_of_nonempty_inter 𝐆[k, H] x y h

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k A]

/-- **The unique closed orbit in a fibre of the affine quotient.** Let a geometrically reductive
group `G` of finite type over an algebraically closed field act on an affine scheme `X` of finite
type. The fibre of `X ⟶ X // G` over a closed point contains exactly one closed orbit of a rational
point. -/
theorem existsUnique_isClosed_orbit_subset_preimage_projection_of_isGeometricallyReductive
    (hH : Bialgebra.IsGeometricallyReductive k H)
    {p : quotient k H A} (hp : IsClosed {p}) :
    ∃! O : Set (𝐗[k, A]).left, IsClosed O ∧ O ⊆ projection k H A ⁻¹' {p} ∧
      ∃ x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A], SchemeAction.orbit 𝐆[k, H] x = O := by
  obtain ⟨x₀, hx₀⟩ := (surjective_projection_of_isGeometricallyReductive (A := A) hH).surj p
  obtain ⟨x, hx, hxp⟩ := SchemeAction.exists_isClosed_orbit_subset_of_isClosed 𝐆[k, H]
    (X := 𝐗[k, A]) (hp.preimage (projection k H A).continuous) ⟨x₀, hx₀⟩ fun g q hq ↦ by
      have h' : (translation 𝐗[k, A] g).hom = (toUnit 𝐗[k, A] ≫ g) • 𝟙 𝐗[k, A] := by
        rw [← comp_translation_hom, Category.id_comp]
      have hq' : projection k H A ((translation 𝐗[k, A] g).hom.left q) = projection k H A q := by
        rw [h', projection_smul_left_apply]
        simp
      exact hq'.trans hq
  refine ⟨_, ⟨hx, hxp, x, rfl⟩, ?_⟩
  rintro _ ⟨hy, hyp, y, rfl⟩
  obtain ⟨a⟩ : Nonempty (𝟙_ (Over (Spec (CommRingCat.of k)))).left := by
    rw [Over.tensorUnit_left]
    infer_instance
  exact orbit_eq_orbit_of_isGeometricallyReductive_of_isClosed_of_projection_eq hH hy hx a
    ((hyp (SchemeAction.left_apply_mem_orbit 𝐆[k, H] y a)).trans
      (hxp (SchemeAction.left_apply_mem_orbit 𝐆[k, H] x a)).symm)

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k A] in
/-- If an orbit meets the closure of another orbit, it lies in that closure. The intersection
point need not be rational. -/
theorem orbit_subset_orbitClosure_of_nonempty_inter
    {x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (h : (SchemeAction.orbit 𝐆[k, H] x ∩ SchemeAction.orbitClosure 𝐆[k, H] y).Nonempty) :
    SchemeAction.orbit 𝐆[k, H] x ⊆ SchemeAction.orbitClosure 𝐆[k, H] y := by
  obtain ⟨q, rfl⟩ := AlgHom.toSection_bijective.2 x
  obtain ⟨r, rfl⟩ := AlgHom.toSection_bijective.2 y
  rw [orbitClosure_eq_zeroLocus_ker_orbitAlgHom r.toUnit_comp_toSection] at h ⊢
  obtain ⟨_, hp, hpy⟩ := h
  obtain ⟨P, rfl⟩ := (SchemeAction.mem_orbit _ _ _).1 hp
  rw [orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom q.toUnit_comp_toSection,
    algSpec_map_left_ofAlgHom] at hpy
  let J := RingHom.ker (orbitAlgHom H r : A →+* H)
  -- A translate of a point vanishing on the stable ideal J still vanishes on J.
  have translate {S : Type u} [CommRing S] [Algebra k S] (p : A →ₐ[k] S)
      (g : WithConv (H →ₐ[k] S)) (hp : J ≤ RingHom.ker (p : A →+* S)) :
      J ≤ RingHom.ker (p.pointAct g : A →+* S) := by
    let f := Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ Commute.all _ _
    have hf : J.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] TensorProduct k A H) ≤
        RingHom.ker (f : TensorProduct k A H →+* S) := by
      refine Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_
      exact (AlgHom.congr_fun
        (Algebra.TensorProduct.lift_comp_includeLeft p g.ofConv (fun _ _ ↦ .all _ _)) b).trans
          (hp hb)
    intro b hb
    exact (AlgHom.pointAct_apply p g b).trans
      (hf (coact_mem_map_includeLeft_ker (orbitAlgHom H r) (coact_orbitAlgHom r) hb))
  -- The intersection may have no rational point. Undo its translation over H/P.
  let I : Ideal H := (P : PrimeSpectrum H).asIdeal
  let _ : I.IsPrime := (P : PrimeSpectrum H).isPrime
  let g := (Ideal.Quotient.mkₐ k I).comp (HopfAlgebra.antipodeAlgHom k H)
  have hg : J ≤ RingHom.ker (g.comp (orbitAlgHom H q) : A →+* H ⧸ I) := by
    intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hpy hb)
  rw [comp_orbitAlgHom] at hg
  have hq := translate _ (WithConv.toConv g)⁻¹ hg
  rw [← AlgHom.pointAct_mul, mul_inv_cancel, AlgHom.pointAct_one] at hq
  -- Descend to k and translate by the universal H-point.
  have hu := translate ((Algebra.ofId k H).comp q) (WithConv.toConv (AlgHom.id k H)) (by
    intro b hb
    have hz : algebraMap k (H ⧸ I) (q b) = 0 := hq hb
    have hb' := (algebraMap k (H ⧸ I)).injective (hz.trans (map_zero _).symm)
    exact (congrArg (algebraMap k H) hb').trans (map_zero _))
  rw [← comp_orbitAlgHom, AlgHom.id_comp] at hu
  refine (SchemeAction.orbit_subset_orbitClosure _ _).trans ?_
  rw [orbitClosure_eq_zeroLocus_ker_orbitAlgHom q.toUnit_comp_toSection]
  exact PrimeSpectrum.zeroLocus_anti_mono_ideal hu

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k A] in
/-- Over any field, a closed orbit of a geometrically reductive group lies in the orbit closure
of every rational point with the same image in the affine quotient. -/
theorem orbit_subset_orbitClosure_of_isGeometricallyReductive_of_isClosed_of_projection_eq
    (hH : Bialgebra.IsGeometricallyReductive k H)
    {x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (hx : IsClosed (SchemeAction.orbit 𝐆[k, H] x))
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
    (h : projection k H A (x.left a) = projection k H A (y.left a)) :
    SchemeAction.orbit 𝐆[k, H] x ⊆ SchemeAction.orbitClosure 𝐆[k, H] y := by
  rw [projection_eq_iff_nonempty_orbitClosure_inter_of_isGeometricallyReductive hH,
    SchemeAction.orbitClosure_def 𝐆[k, H] x, hx.closure_eq] at h
  exact orbit_subset_orbitClosure_of_nonempty_inter h

end Field

end TauCeti.ComoduleAlgebra.AffineQuotient
