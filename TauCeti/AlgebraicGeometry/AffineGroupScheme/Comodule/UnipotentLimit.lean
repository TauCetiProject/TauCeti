/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.PointLimit
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FieldPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Density
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.StabilizerHopfIdeal
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.HilbertMumford
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.RingTheory.Finite.FiberPoints
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Unipotent elements reach the limits in an orbit

Let an affine group `G = Spec H` of finite type over an algebraically closed field `k` act on an
affine scheme `X = Spec A`. Let `q` be the limit of the rational point `p` of `X` along a
cocharacter `λ` of `G`, and suppose that `q` is in the orbit of `p`. This file proves that
`q = p · u` for a point `u` of the dynamic unipotent subgroup `U(λ⁻¹)`. The opposite cocharacter
`λ⁻¹` appears because `G` acts on the right: for `u` in `U(λ⁻¹)`, the points `λ(t)⁻¹ u λ(t)` tend to
`1` as `t → 0`.

The characteristic is arbitrary. The group `G` does not need to be connected, reductive or reduced,
the scheme `X` does not need to be of finite type, and the orbit does not need to be closed.

## Outline of the proof

Let `G` be reduced and let `X` be of finite type. The big cell `U(λ⁻¹) P(λ)` contains an open
neighbourhood of `1` in `G`, and the orbit map of `q` is open onto the orbit. So each point of the
orbit that is near `q` is `q · a v` with `a` in `P(λ)` and `v` in `U(λ⁻¹)`. This applies to
`p · λ(t)` for some `t`. The point `p · λ(t) v⁻¹ = q · a` has a limit along `λ` and also a limit
along `λ⁻¹`, so it is equal to its limit `q` along `λ`. As `λ` fixes `q`, the element
`u = λ(t) v⁻¹ λ(t)⁻¹` has the required property.

In general, the nilradical of `H` does not change the rational points of `G`. Finitely many
functions on `X` detect the stabilizer of `p`, so a finite-dimensional subcomodule of `A` replaces
`A`.

## Main results

* `BialgHom.IsCocharacterLimit.exists_mem_unipotent_pointAct_eq`: the theorem above.
* `BialgHom.IsCocharacterLimit.exists_mem_unipotent_pointAct_eq_of_hasClosedOrbit`: if the orbit of
  `p` is closed, then each limit of `p` along a cocharacter is reached by a unipotent element.

## References

* M. Bate, B. Martin, G. Röhrle, R. Tange, *Closed orbits and uniform S-instability in geometric
  invariant theory*, Trans. Amer. Math. Soc. 365 (2013), 3643–3673, Theorem 3.3.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter TauCeti.ComoduleAlgebra

universe u

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing A] [Algebra k A]
  [ComoduleAlgebra k H A] {p q : A →ₐ[k] k}

/-- The orbit map is open onto the orbit, in terms of rational points: if `f` does not vanish at
`g`, then the translates of `q` by points at which `f` does not vanish contain all points of the
orbit in a principal open neighbourhood of `q · g`. -/
private theorem AlgHom.exists_forall_pointAct_apply_ne_zero_exists_pointAct_eq [IsReduced H]
    [Algebra.FiniteType k A] (q : A →ₐ[k] k) {g : WithConv (H →ₐ[k] k)} {f : H}
    (hf : g.ofConv f ≠ 0) :
    ∃ a : A, q.pointAct g a ≠ 0 ∧ ∀ g' : WithConv (H →ₐ[k] k), q.pointAct g' a ≠ 0 →
      ∃ h : WithConv (H →ₐ[k] k), h.ofConv f ≠ 0 ∧ q.pointAct h = q.pointAct g' := by
  let y (h : WithConv (H →ₐ[k] k)) : PrimeSpectrum H :=
    ⟨RingHom.ker (h.ofConv : H →+* k), RingHom.ker_isPrime _⟩
  have hy (h : WithConv (H →ₐ[k] k)) (a : A) :
      a ∈ (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H) (y h)).asIdeal ↔
        q.pointAct h a = 0 := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe,
      RingHom.coe_coe, ← AlgHom.comp_apply, h.ofConv_comp_orbitAlgHom]
  have hya (h : WithConv (H →ₐ[k] k)) (a : A) :
      PrimeSpectrum.comap (orbitAlgHom H q : A →+* H) (y h) ∈ PrimeSpectrum.basicOpen a ↔
        q.pointAct h a ≠ 0 :=
    (PrimeSpectrum.mem_basicOpen _ _).trans (hy h a).not
  have hyf : y g ∈ PrimeSpectrum.basicOpen f :=
    (PrimeSpectrum.mem_basicOpen _ _).mpr (mt RingHom.mem_ker.mp hf)
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp <|
    isOpenMap_rangeFactorization_comap_orbitAlgHom (H := H) q _
      (PrimeSpectrum.isOpen_basicOpen (a := f))
  obtain ⟨_, ⟨a, rfl⟩, ha, haW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      ((Set.ext_iff.mp hWU (Set.rangeFactorization _ (y g))).mpr ⟨y g, hyf, rfl⟩) hW
  refine ⟨a, (hya g a).mp ha, fun g' hg' ↦ ?_⟩
  obtain ⟨P, hP, hPg⟩ := (Set.ext_iff.mp hWU (Set.rangeFactorization _ (y g'))).mp
    (haW ((hya g' a).mpr hg'))
  replace hPg : PrimeSpectrum.comap (orbitAlgHom H q : A →+* H) P =
      PrimeSpectrum.comap (orbitAlgHom H q : A →+* H) (y g') :=
    (Set.rangeFactorization_eq_rangeFactorization_iff _ _).mp hPg
  have hker : RingHom.ker (q.pointAct g' : A →+* k) ≤
      P.asIdeal.comap (orbitAlgHom H q : A →+* H) := fun b hb ↦ by
    rw [← PrimeSpectrum.comap_asIdeal, hPg]
    exact (hy g' b).mpr (RingHom.mem_ker.mp hb)
  obtain ⟨h, hh, hhf⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k)
    ((RingHom.ker (q.pointAct g' : A →+* k)).map (orbitAlgHom H q : A →+* H)) (x := f) fun hf ↦
      (PrimeSpectrum.mem_basicOpen _ _).mp hP <|
        P.isPrime.radical_le_iff.mpr (Ideal.map_le_iff_le_comap.mpr hker) hf
  refine ⟨toConv h, hhf, ?_⟩
  rw [← (toConv h).ofConv_comp_orbitAlgHom, ofConv_toConv,
    AlgHom.comp_eq_ofId_comp_iff_map_ker_le.mpr hh, Algebra.ofId_self, AlgHom.id_comp]

/-- The main theorem for a smooth group `G` and a scheme `X` of finite type. -/
private theorem BialgHom.IsCocharacterLimit.exists_mem_unipotent_of_smooth [Algebra.Smooth k H]
    [IsReduced H] [Algebra.FiniteType k A]
    {l : H →ₐc[k] LaurentPolynomial k} (h : l.IsCocharacterLimit p q)
    (hq : ∃ g : WithConv (H →ₐ[k] k), p.pointAct g = q) :
    ∃ u ∈ unipotent k l.oppositeCocharacter, p.pointAct u = q := by
  obtain ⟨g, rfl⟩ := hq
  set q := p.pointAct g with hq
  have hp : q.pointAct g⁻¹ = p := by
    rw [hq, ← AlgHom.pointAct_mul, mul_inv_cancel, AlgHom.pointAct_one]
  -- The points with `f ≠ 0` are in the big cell.
  obtain ⟨f, hf, hcell⟩ :=
    l.oppositeCocharacter.exists_forall_ne_zero_exists_unipotent_mul_parabolic_eq (F := k) (B := k)
      (one_mem _) (one_mem _)
  rw [one_mul] at hf
  rw [l.oppositeCocharacter_oppositeCocharacter] at hcell
  -- The points of the orbit with `a ≠ 0` are the translates of `q` by inverses of such points.
  obtain ⟨a, ha, horb⟩ := q.exists_forall_pointAct_apply_ne_zero_exists_pointAct_eq (H := H)
    (g := 1) (f := HopfAlgebra.antipode k f) (by rwa [← WithConv.algHom_inv_apply, inv_one])
  rw [AlgHom.pointAct_one] at ha
  obtain ⟨t, ht⟩ := h.exists_pointAct_pointsHom_apply_ne_zero ha
  obtain ⟨x, hx, hxt⟩ := horb (g⁻¹ * pointsHom k l t) (by rwa [AlgHom.pointAct_mul, hp])
  rw [← WithConv.algHom_inv_apply] at hx
  obtain ⟨v, hv, b, hb, hvb⟩ := hcell _ hx
  rw [AlgHom.pointAct_mul, hp, ← inv_inv x, ← hvb, mul_inv_rev] at hxt
  have h1 := (h.pointAct_pointsHom t).pointAct_inv_eq (inv_mem hb) (inv_mem hv) hxt
  rw [inv_inv] at h1
  refine ⟨pointsHom k l t * v * (pointsHom k l t)⁻¹, conj_mem_unipotent ?_ hv, ?_⟩
  · exact levi_le_parabolic ((levi_oppositeCocharacter (A := k) l).symm ▸ pointsHom_mem_levi t)
  · rw [AlgHom.pointAct_mul, AlgHom.pointAct_mul, h1, ← map_inv, h.pointAct_pointsHom_eq]

/-- The main theorem for a scheme `X` of finite type. -/
private theorem BialgHom.IsCocharacterLimit.exists_mem_unipotent_of_finiteType
    [Algebra.FiniteType k A]
    {l : H →ₐc[k] LaurentPolynomial k} (h : l.IsCocharacterLimit p q)
    (hq : ∃ g : WithConv (H →ₐ[k] k), p.pointAct g = q) :
    ∃ u ∈ unipotent k l.oppositeCocharacter, p.pointAct u = q := by
  obtain ⟨g, hg⟩ := hq
  -- Replace `G` by its largest reduced closed subgroup `Spec (H ⧸ J)`, which is smooth and has the
  -- same rational points.
  let J : Ideal H := (HopfIdeal.vanishingIdeal (k := k) (H := H) ⊤).toIdeal
  have hJ : ∀ x ∈ J, IsNilpotent x := fun x hx ↦
    (forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := k) x).mp fun φ ↦
      (HopfIdeal.mem_vanishingIdeal _ _).mp hx ⟨toConv φ, trivial⟩
  let f : H →ₐc[k] H ⧸ J := Bialgebra.Quotient.mkBialgHom J
  obtain ⟨l, rfl⟩ : ∃ l' : H ⧸ J →ₐc[k] LaurentPolynomial k, l'.comp f = l :=
    ⟨Bialgebra.Quotient.liftBialgHom J l fun x hx ↦ ((hJ x hx).map l).eq_zero,
      Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _⟩
  obtain ⟨g, rfl⟩ : ∃ g' : WithConv (H ⧸ J →ₐ[k] k), BialgHom.mapDomain f g' = g :=
    ⟨toConv (Ideal.Quotient.liftₐ J g.ofConv fun x hx ↦ ((hJ x hx).map g.ofConv).eq_zero),
      WithConv.ext <| AlgHom.ext fun x ↦
        (BialgHom.mapDomain_apply_apply f _ x).trans (Ideal.Quotient.lift_mk J _ _)⟩
  let := Corestrict (A := A) f
  obtain ⟨u, hu, hpu⟩ := BialgHom.IsCocharacterLimit.exists_mem_unipotent_of_smooth
    ((BialgHom.isCocharacterLimit_corestrict_iff f l).mpr h)
    ⟨g, (BialgHom.pointAct_corestrict f p g).trans hg⟩
  exact ⟨BialgHom.mapDomain f u,
    BialgHom.oppositeCocharacter_comp l f ▸ mapDomain_mem_unipotent f _ hu,
    (BialgHom.pointAct_corestrict f p u).symm.trans hpu⟩

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

/-- **Unipotent elements reach the limits in an orbit.** Let `G = Spec H` be of finite type over an
algebraically closed field and let it act on `Spec A`. If the limit `q` of a rational point `p`
along a cocharacter `λ` of `G` is a translate of `p`, then it is the translate of `p` by a point of
the dynamic unipotent subgroup `U(λ⁻¹)`. -/
theorem BialgHom.IsCocharacterLimit.exists_mem_unipotent_pointAct_eq
    {l : H →ₐc[k] LaurentPolynomial k} (h : l.IsCocharacterLimit p q)
    (hq : ∃ g : WithConv (H →ₐ[k] k), p.pointAct g = q) :
    ∃ u ∈ unipotent k l.oppositeCocharacter, p.pointAct u = q := by
  obtain ⟨g, rfl⟩ := hq
  have := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨s, hs⟩ := p.exists_finset_forall_pointAct_eq_iff H
  obtain ⟨V, hV, hsV⟩ := Subcomodule.exists_finite_subcomodule_of_fg (R := k) (C := H)
    (Submodule.span k (s : Set A)) ⟨s, rfl⟩
  have : Module.Finite k V := hV
  let φ : SymmetricAlgebra k V →ₐ[k] A := SymmetricAlgebra.lift (Subcomodule.subtype V).toLinearMap
  have hφ := coact_lift (Subcomodule.subtype V)
  obtain ⟨u, hu, hpu⟩ := (h.comp_algHom hφ).exists_mem_unipotent_of_finiteType
    ⟨g, AlgHom.pointAct_comp p g hφ⟩
  have hfix : p.pointAct (u * g⁻¹) = p := by
    have hV : (p.comp φ).pointAct (u * g⁻¹) = p.comp φ := by
      rw [AlgHom.pointAct_mul, hpu, ← AlgHom.pointAct_comp p g hφ, ← AlgHom.pointAct_mul,
        mul_inv_cancel, AlgHom.pointAct_one]
    rw [AlgHom.pointAct_comp p _ hφ] at hV
    have h := (hs (S := k) (u * g⁻¹)).mpr fun a ha ↦ by
      simpa [φ] using DFunLike.congr_fun hV
        (SymmetricAlgebra.ι k V ⟨a, hsV (Submodule.subset_span ha)⟩)
    simpa only [Algebra.ofId_self, AlgHom.id_comp] using h
  refine ⟨u, hu, ?_⟩
  rw [← inv_mul_cancel_right u g, AlgHom.pointAct_mul, hfix]

/-- **A closed orbit contains its limits, by unipotent elements.** If the orbit of a rational point
`p` is closed, then each limit of `p` along a cocharacter `λ` of `G` is the translate of `p` by a
point of the dynamic unipotent subgroup `U(λ⁻¹)`. -/
theorem BialgHom.IsCocharacterLimit.exists_mem_unipotent_pointAct_eq_of_hasClosedOrbit
    {l : H →ₐc[k] LaurentPolynomial k} (h : l.IsCocharacterLimit p q) (hp : HasClosedOrbit H p) :
    ∃ u ∈ unipotent k l.oppositeCocharacter, p.pointAct u = q :=
  h.exists_mem_unipotent_pointAct_eq <|
    h.exists_pointAct_eq_of_isClosed_orbit p.toUnit_comp_toSection (hasClosedOrbit_iff.mp hp)
