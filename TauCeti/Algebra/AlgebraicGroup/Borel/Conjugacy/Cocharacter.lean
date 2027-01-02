/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Commuting conjugates of cocharacters, and twisted conjugacy

Let `G` be an affine group of finite type over an algebraically closed field `k`. The image of a
cocharacter is a torus, and the maximal tori of `G` are conjugate. So for two cocharacters `l` and
`m` some rational conjugate of `m` commutes with `l`, which means that it factors through the
centralizer `Z(l)`. Neither smoothness nor connectedness of `G` is assumed. If `l` and `m` factor
through a closed subgroup of finite type, then the conjugating point can be taken in this subgroup,
and for this `G` need not be of finite type.

This controls twisted conjugacy. Let `σ` be an endomorphism of `G` that fixes the cocharacter `l`,
and suppose that `T = Z(l)` is commutative, as for a regular cocharacter of a maximal torus of a
reductive group. If `t` and `t' = g t σ(g)⁻¹` are both in `T(k)`, then `t' = n t σ(n)⁻¹` for a point
`n` that normalizes `T`. For the proof let `Q` be the closed subgroup of the points fixed by
`x ↦ t' σ(x) t'⁻¹`. The cocharacters `l` and `g l g⁻¹` factor through `Q`, so there is a point `z`
of `Q` such that `z g l g⁻¹ z⁻¹` commutes with `l`, and `n = z g` has the required properties.

For `σ = 1` and semisimple points the corresponding statement for maximal tori is
`TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_forall_mul_mul_inv_eq`.

## Main results

* `BialgHom.exists_leviDefiningHopfIdeal_le_ker_conjCocharacter`: a conjugate of `m` factors through
  `Z(l)`.
* `BialgHom.exists_mem_quotientPointsSubgroup_leviDefiningHopfIdeal_le_ker_conjCocharacter`: the
  conjugating point can be taken in a closed subgroup of finite type through which `l` and `m`
  factor.
* `BialgHom.exists_mem_stabilizer_mul_mul_mapDomain_inv_eq`: `σ`-conjugate points of `T` are
  `σ`-conjugate by a point that normalizes `T`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10.
* T. A. Springer, *Twisted conjugacy in simply connected groups*, Transform. Groups 11 (2006).
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **Two cocharacters commute after conjugation.** Over an algebraically closed field, some
rational conjugate of the cocharacter `m` factors through the centralizer `Z(l)` of `l`. -/
theorem exists_leviDefiningHopfIdeal_le_ker_conjCocharacter (l m : H →ₐc[k] LaurentPolynomial k) :
    ∃ g : WithConv (H →ₐ[k] k),
      (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker (m.conjCocharacter g).toAlgHom.toRingHom := by
  obtain ⟨I, hI, hIT⟩ := HopfIdeal.exists_isMaximalTorus_le (.of k H)
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (H := .of k H) (CommHopfAlgCat.ofHom l))
  obtain ⟨J, hJ, hJT⟩ := HopfIdeal.exists_isMaximalTorus_le (.of k H)
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (H := .of k H) (CommHopfAlgCat.ofHom m))
  obtain ⟨g, rfl⟩ := hJT.exists_conjugate_eq hIT
  have : Coalgebra.IsCocomm k (H ⧸ (J.conjugate g).toIdeal) := hIT.torus.isCocomm k _
  refine ⟨g, leviDefiningHopfIdeal_le_ker_of_isCocomm (I := J.conjugate g)
    (fun y hy ↦ by simpa [HopfIdeal.mem_ker] using hI hy) fun x hx ↦ ?_⟩
  have hx' := hJ (HopfIdeal.mem_conjugate.mp hx)
  rw [HopfIdeal.mem_ker, CommHopfAlgCat.hom_ofHom] at hx'
  rwa [mem_ker_toAlgHom_toRingHom, conjCocharacter_apply]

omit [Algebra.FiniteType k H] in
/-- If the cocharacters `l` and `m` factor through the closed subgroup cut out by `Q`, and this
subgroup is of finite type, then a conjugate of `m` by one of its rational points factors through
the centralizer `Z(l)`. The ambient group need not be of finite type. -/
theorem exists_mem_quotientPointsSubgroup_leviDefiningHopfIdeal_le_ker_conjCocharacter
    {Q : HopfIdeal k H} [Algebra.FiniteType k (H ⧸ Q.toIdeal)] {l m : H →ₐc[k] LaurentPolynomial k}
    (hl : Q.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    (hm : Q.toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    ∃ q ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) Q (CommAlgCat.of k k),
      (leviDefiningHopfIdeal l).toIdeal ≤
        RingHom.ker (m.conjCocharacter q).toAlgHom.toRingHom := by
  let p := Bialgebra.Quotient.mkBialgHom (R := k) Q.toIdeal
  obtain ⟨g, hg⟩ := exists_leviDefiningHopfIdeal_le_ker_conjCocharacter
    (H := H ⧸ Q.toIdeal)
    (Bialgebra.Quotient.liftBialgHom Q.toIdeal l hl)
    (Bialgebra.Quotient.liftBialgHom Q.toIdeal m hm)
  refine ⟨p.mapDomain g, (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr
    (Q.mem_range_mapDomain_mkBialgHom_iff.mp (Set.mem_range_self g)), ?_⟩
  refine (mem_levi_iff_toIdeal_le_ker l (toConv (m.conjCocharacter _).toAlgHom)).mp ?_
  have h := (mem_levi_iff_of_surjective p Ideal.Quotient.mk_surjective _ _).mp
    ((mem_levi_iff_toIdeal_le_ker _ (toConv (conjCocharacter _ g).toAlgHom)).mpr hg)
  have e := conjCocharacter_comp p (Bialgebra.Quotient.liftBialgHom Q.toIdeal m hm) g
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at e h
  rwa [← e, ← mapDomain_toConv_toAlgHom]

/-- **Twisted conjugacy in the centralizer of a cocharacter is realized by its normalizer.** Let the
endomorphism `σ` of `G` fix the cocharacter `l`, and let the centralizer `T = Z(l)` be commutative.
If the points `t` and `g t σ(g)⁻¹` are both in `T`, then there is a rational point `n` of the
normalizer of `T` with `n t σ(n)⁻¹ = g t σ(g)⁻¹`. -/
theorem exists_mem_stabilizer_mul_mul_mapDomain_inv_eq {σ : H →ₐc[k] H}
    {l : H →ₐc[k] LaurentPolynomial k} (hσ : l.comp σ = l)
    [Coalgebra.IsCocomm k (H ⧸ (leviDefiningHopfIdeal l).toIdeal)]
    {t g : WithConv (H →ₐ[k] k)} (ht : t ∈ levi k l)
    (hg : g * t * (σ.mapDomain g)⁻¹ ∈ levi k l) :
    ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) (leviDefiningHopfIdeal l),
      n * t * (σ.mapDomain n)⁻¹ = g * t * (σ.mapDomain g)⁻¹ := by
  set t' := g * t * (σ.mapDomain g)⁻¹ with ht'
  let φ : H →ₐc[k] H := σ.comp (HopfAlgebra.pointConjugationBialgEquiv t').toBialgHom
  let Q : HopfIdeal k H := CommHopfAlgCat.fixedPointsHopfIdeal (H := .of k H)
    fun _ : Unit ↦ CommHopfAlgCat.ofHom φ
  have hQ (m : H →ₐc[k] LaurentPolynomial k) (hm : (m.comp σ).conjCocharacter t' = m) :
      Q.toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom := by
    rw [← CommHopfAlgCat.hom_ofHom m, CommHopfAlgCat.fixedPointsHopfIdeal_toIdeal_le_ker_iff]
    intro _
    rw [← CommHopfAlgCat.ofHom_comp, ← comp_assoc, ← conjCocharacter_def, hm]
  have hlQ := hQ l (by rwa [hσ, conjCocharacter_eq_self_iff])
  have hgt : t' * σ.mapDomain g = g * t := by rw [ht', inv_mul_cancel_right]
  have hmQ := hQ (l.conjCocharacter g) (by
    rw [conjCocharacter_comp, hσ, conjCocharacter_conjCocharacter, hgt,
      ← conjCocharacter_conjCocharacter, (conjCocharacter_eq_self_iff l t).mpr ht])
  obtain ⟨z, hz, h⟩ :=
    exists_mem_quotientPointsSubgroup_leviDefiningHopfIdeal_le_ker_conjCocharacter hlQ hmQ
  rw [conjCocharacter_conjCocharacter] at h
  refine ⟨z * g, ?_, ?_⟩
  · have : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient (.of k H)
        (leviDefiningHopfIdeal (l.conjCocharacter (z * g)))) := by
      let e := (leviDefiningHopfIdeal l).quotientConjugationEquiv _ (z * g)
        (leviDefiningHopfIdeal_conjCocharacter l (z * g))
      exact TauCeti.Coalgebra.IsCocomm.of_surjective e.symm e.symm.surjective
    rw [MulAction.mem_stabilizer_iff, HopfIdeal.smul_eq_conjugate,
      ← leviDefiningHopfIdeal_conjCocharacter]
    exact leviDefiningHopfIdeal_eq_of_isCocomm h
  · have hφ := (CommHopfAlgCat.mem_quotientPointsSubgroup_fixedPointsHopfIdeal_iff _ _ _).mp hz ()
    rw [CommHopfAlgCat.hom_ofHom] at hφ
    have hz' : t' * σ.mapDomain z * t'⁻¹ = z := by
      rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, ← MonoidHom.comp_apply,
        ← mapDomain_comp]
      exact hφ
    calc z * g * t * (σ.mapDomain (z * g))⁻¹ = z * t' * (σ.mapDomain z)⁻¹ := by
          rw [map_mul, ht']; group
      _ = t' := mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp hz').symm

end BialgHom
