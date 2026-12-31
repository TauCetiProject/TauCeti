/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.FieldTheory.IsAlgClosed.Units
public import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Twisted conjugacy classes of points of a torus

Let `σ` be an endomorphism of an affine group `G` over an algebraically closed field `k`, and let
`T = D(X)` be a diagonalizable closed subgroup on which `σ` acts through the endomorphism `f` of
`X`. The points of `T` are the characters `χ : X →* kˣ`. This file describes when two points of
`T(k)` are conjugate in `G(k)` for the twisted conjugation `t ↦ g t σ(g)⁻¹`.

Two points are conjugate under `T(k)` exactly when their characters agree on the subgroup `X ^ f`
of characters fixed by `f`. The points of `G(k)` that are fixed by `σ` and normalize `T` act on
`X ^ f` through the group `W` of `BialgHom.weylGroupOfFixedPoints`. So the orbit under `W` of the
restriction of `χ` to `X ^ f` determines the twisted conjugacy class of `χ`. This gives a map from
the `W`-orbits of characters of `X ^ f` to the twisted conjugacy classes in `G(k)`. Its image is
the set of the classes that meet `T(k)`. This part needs only a commutative base ring with a
divisible group of units.

The map is injective if `G` is of finite type and two conditions hold.

* There is a cocharacter `ψ` of `T` that is fixed by `f` and whose centralizer in `G` is `T`. For a
  maximal torus `T` of a connected reductive group `G` and an automorphism `σ` that preserves `T`
  and a Borel subgroup containing it, the sum of the positive coroots is such a cocharacter.
* Every element of the Weyl group that commutes with `f` has a representative fixed by `σ`.
  This holds for `σ = 1`, by `BialgHom.weylGroupOfFixedPoints_id`. Without this condition the group
  `W` can be too small. An example is the conjugation `σ` of `GL₂` by a diagonal matrix that is not
  central, for the diagonal torus. Then `f = 1`, and `W` is trivial.

The proof uses no Bruhat decomposition. By `BialgHom.exists_mem_stabilizer_mul_mul_mapDomain_inv_eq`
a twisted conjugation between points of `T` is realized by a point `n` of the normalizer of `T`.
Then `σ(n)` and `n` differ by a point of `T`, so the Weyl group element of `n` commutes with `f`.

## Main definitions

* `BialgHom.twistedConjClassOfOrbit`: the map from the orbits to the twisted conjugacy classes.

## Main results

* `BialgHom.mk_mapDomain_eq_mk_mapDomain_iff`: the criterion for twisted conjugacy of points of `T`.
* `BialgHom.range_twistedConjClassOfOrbit`, `BialgHom.twistedConjClassOfOrbit_injective`: the image
  of the map, and its injectivity.

## References

* A. Borel, *Automorphic L-functions*, §6.
* T. A. Springer, *Twisted conjugacy in simply connected groups*, Transform. Groups 11 (2006).
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

universe u

variable {X : Type*} [CommGroup X] {f : X →* X}

section Semiring

variable {R L : Type*} [CommSemiring R] [Semiring L] [HopfAlgebra R L] {σ : L →ₐc[R] L}
  {π : L →ₐc[R] MonoidAlgebra R X}

/-- Let `n` be a point of `G` that is fixed by `σ` and acts on `D(X)` through `w`. Then the twisted
conjugation by the product of `n` with the point `u` of `D(X)` takes the point `χ` of `D(X)` to
`(u / u ∘ f) * (χ ∘ w)`. -/
theorem ConjugatesBy.mul_mul_mapDomain_mul_inv {A : Type*} [CommSemiring A] [Algebra R A]
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) {n : WithConv (L →ₐ[R] A)}
    {w : X →* X} (hw : π.ConjugatesBy n w) (hn : σ.mapDomain n = n) (u χ : X →* Aˣ) :
    π.mapDomain (pointsMulEquiv.symm u) * n * π.mapDomain (pointsMulEquiv.symm χ) *
        (σ.mapDomain (π.mapDomain (pointsMulEquiv.symm u) * n))⁻¹ =
      π.mapDomain (pointsMulEquiv.symm (u / u.comp f * χ.comp w)) := by
  have hσu : σ.mapDomain (π.mapDomain (pointsMulEquiv.symm u)) =
      π.mapDomain (pointsMulEquiv.symm (u.comp f)) := by
    rw [← MonoidHom.comp_apply, ← mapDomain_comp, hσ, mapDomain_comp, MonoidHom.comp_apply,
      ← pointsMap, pointsMap_pointsMulEquiv_symm_apply]
  rw [map_mul, hn, hσu, mul_assoc _ n, hw.mul_mapDomain, pointsMap_pointsMulEquiv_symm_apply,
    mul_inv_rev, mul_assoc, mul_assoc, mul_inv_cancel_left, ← map_inv, ← map_mul, ← map_mul,
    ← map_inv, ← map_mul, ← map_mul]
  refine congrArg (fun c ↦ π.mapDomain (pointsMulEquiv.symm c)) (MonoidHom.ext fun x ↦ ?_)
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- If the characters `χ'` and `χ` of `X` satisfy `χ' = χ ∘ w` on `X ^ f` for an element `w` of the
Weyl group of the fixed points of `σ`, then the corresponding points of `D(X)` are `σ`-conjugate
in `G`. The unit group of `R` is assumed to be divisible. -/
theorem mk_mapDomain_eq_of_mem_weylGroupOfFixedPoints [IsRootableBy Rˣ ℕ]
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) {w : MulAut X}
    (hw : w ∈ weylGroupOfFixedPoints σ π) {χ χ' : X →* Rˣ}
    (h : ∀ x ∈ fixedSubgroup f, χ' x = χ (w x)) :
    MonoidHom.TwistedConjClasses.mk (σ.mapDomain (A := R)) (π.mapDomain (pointsMulEquiv.symm χ')) =
      .mk (σ.mapDomain (A := R)) (π.mapDomain (pointsMulEquiv.symm χ)) := by
  obtain ⟨n, hn, hnw⟩ := mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy.mp hw
  -- The quotient of the characters is trivial on the kernel of `x ↦ x / f x`, so it is `u / u ∘ f`.
  obtain ⟨u, hu⟩ := (MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy
    (MonoidHom.id X / f) (χ' / χ.comp (w : X →* X))).mpr fun x hx ↦ by
      have hx' : x ∈ fixedSubgroup f := by
        simpa [MonoidHom.mem_ker, div_eq_one, eq_comm (a := x)] using hx
      simp [MonoidHom.mem_ker, h x hx']
  refine MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr ⟨_, (hnw.mul_mul_mapDomain_mul_inv hσ hn u χ
    ).trans (congrArg (fun c ↦ π.mapDomain (pointsMulEquiv.symm c)) ?_)⟩
  exact MonoidHom.ext fun x ↦ (eq_div_iff_mul_eq'.mp <| by simpa using DFunLike.congr_fun hu x)

variable [Nontrivial R] [IsRootableBy Rˣ ℕ] (hπ : Function.Surjective π)
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)

/-- **The twisted conjugacy class of an orbit.** The class in `G(R)` under `σ`-conjugation of a
point of `D(X)` depends only on the orbit of its restriction to `X ^ f` under the Weyl group of the
fixed points of `σ` (`BialgHom.twistedConjClassOfOrbit_mk`). Every character of `X ^ f` is a
restriction, because `Rˣ` is assumed to be divisible. -/
noncomputable def twistedConjClassOfOrbit
    (O : (1 : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction Rˣ)).AffineOrbits) :
    (σ.mapDomain (A := R)).TwistedConjClasses :=
  .mk _ (π.mapDomain (pointsMulEquiv.symm (MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (fixedSubgroup f).subtype_injective (Quotient.out O)).choose))

@[simp]
theorem twistedConjClassOfOrbit_mk (χ : X →* Rˣ) :
    twistedConjClassOfOrbit hπ hσ (Quotient.mk'' (χ.comp (fixedSubgroup f).subtype)) =
      .mk _ (π.mapDomain (pointsMulEquiv.symm χ)) := by
  let O : (1 : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction Rˣ)).AffineOrbits :=
    Quotient.mk'' (χ.comp (fixedSubgroup f).subtype)
  obtain ⟨w, hw⟩ := CrossedCocycle.affineOrbits_mk_eq_mk_iff.mp (Quotient.out_eq' O)
  refine mk_mapDomain_eq_of_mem_weylGroupOfFixedPoints hσ (w⁻¹).property fun x hx ↦ ?_
  -- The chosen character extends the chosen representative of the orbit `O`.
  have h := (MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (fixedSubgroup f).subtype_injective (Quotient.out O)).choose_spec
  simpa [← map_inv, ← MulAut.inv_def] using DFunLike.congr_fun (h.trans hw.symm) ⟨x, hx⟩

/-- The twisted conjugacy classes of the orbits are the classes that contain a point of `D(X)`. -/
theorem range_twistedConjClassOfOrbit : Set.range (twistedConjClassOfOrbit hπ hσ) =
    Set.range fun t ↦ .mk (σ.mapDomain (A := R)) (π.mapDomain t) := by
  ext c
  constructor
  · rintro ⟨O, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, (twistedConjClassOfOrbit_mk hπ hσ (pointsMulEquiv t)).trans
      (by rw [MulEquiv.symm_apply_apply])⟩

end Semiring

section Field

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {σ : H →ₐc[k] H} {π : H →ₐc[k] MonoidAlgebra k X}
  (hπ : Function.Surjective π) {ψ : X →* Multiplicative ℤ}

include hπ in
/-- **Twisted conjugacy of points of `T = D(X)` is realized by the normalizer of `T`.** Suppose that
`T` is the centralizer of its cocharacter `ψ` and that `f` fixes `ψ`. If the points `t` and `t'` of
`T` satisfy `t' = g t σ(g)⁻¹`, then `t' = n t σ(n)⁻¹` for a point `n` that acts on `T` through an
automorphism `w` of `X` which commutes with `f`. -/
theorem exists_conjugatesBy_mul_mapDomain_mul_inv_eq
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π) (hψf : ψ.comp f = ψ)
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    {t t' : WithConv (MonoidAlgebra k X →ₐ[k] k)} {g : WithConv (H →ₐ[k] k)}
    (h : g * π.mapDomain t * (σ.mapDomain g)⁻¹ = π.mapDomain t') :
    ∃ (n : WithConv (H →ₐ[k] k)) (w : MulAut X), π.ConjugatesBy n w.toMonoidHom ∧
      (w : X →* X).comp f = f.comp (w : X →* X) ∧
      n * π.mapDomain t * (σ.mapDomain n)⁻¹ = π.mapDomain t' := by
  have hI := (π.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective_iff hπ).mpr hψ
  have : Coalgebra.IsCocomm k
      (CommHopfAlgCat.quotient (.of k H) (leviDefiningHopfIdeal (π.cocharacter ψ))) := by
    rw [hI]
    let e := HopfIdeal.kerLiftBialgEquiv π hπ
    exact TauCeti.Coalgebra.IsCocomm.of_surjective e.symm e.symm.surjective
  have hσψ : (π.cocharacter ψ).comp σ = π.cocharacter ψ := by
    have hψ' : ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ).comp
        (MonoidAlgebra.mapDomainBialgHom k f) =
        (BialgHom.id k (MonoidAlgebra k X)).cocharacter (ψ.comp f) := by
      ext; simp [-cocharacter_id_comp]
    rw [cocharacter_comp, hσ, ← cocharacter_id_comp, ← BialgHom.comp_assoc, hψ', hψf,
      cocharacter_id_comp]
  obtain ⟨n, hn, hnt⟩ := exists_mem_stabilizer_mul_mul_mapDomain_inv_eq hσψ
    (π.mapDomain_mem_levi_cocharacter ψ t)
    (h ▸ π.mapDomain_mem_levi_cocharacter ψ t')
  rw [h] at hnt
  rw [MulAction.mem_stabilizer_iff, HopfIdeal.smul_eq_conjugate, hI, ← mem_normalizerPoints] at hn
  obtain ⟨w, hw⟩ : ∃ w : MulAut X, π.ConjugatesBy n w.toMonoidHom :=
    ⟨_, conjugatesBy_normalizerCharacterHom hπ ⟨n, hn⟩⟩
  refine ⟨n, w, hw, ?_, hnt⟩
  -- `σ(n)` differs from `n` by a point of the torus, so it acts through the same automorphism.
  have hs := hw.mul_mapDomain t
  have hσn : σ.mapDomain n = π.mapDomain (t'⁻¹ * pointsMap w.toMonoidHom t) * n := by
    rw [map_mul, map_inv, mul_assoc, ← hs, ← hnt]
    group
  exact hw.comp_eq_comp_of_mapDomain hπ hσ (by
    rw [hσn]; exact (conjugatesBy_mapDomain _).mul hw)

include hπ in
/-- **The criterion for twisted conjugacy of points of `T = D(X)`.** Suppose that `T` is the
centralizer of its cocharacter `ψ`, that `f` fixes `ψ`, and that every element of the Weyl group
that commutes with `f` has a representative fixed by `σ`. Then the points `χ'` and `χ` of `T` are
`σ`-conjugate in `G` exactly when `χ' = χ ∘ w` on `X ^ f` for an element `w` of the Weyl group of
the fixed points of `σ`. -/
theorem mk_mapDomain_eq_mk_mapDomain_iff
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π) (hψf : ψ.comp f = ψ)
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hW : ∀ w ∈ weylGroup π hπ, (w : X →* X).comp f = f.comp (w : X →* X) →
      w ∈ weylGroupOfFixedPoints σ π) {χ χ' : X →* kˣ} :
    MonoidHom.TwistedConjClasses.mk (σ.mapDomain (A := k)) (π.mapDomain (pointsMulEquiv.symm χ')) =
        .mk (σ.mapDomain (A := k)) (π.mapDomain (pointsMulEquiv.symm χ)) ↔
      ∃ w ∈ weylGroupOfFixedPoints σ π, ∀ x ∈ fixedSubgroup f, χ' x = χ (w x) := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, h⟩ ↦ mk_mapDomain_eq_of_mem_weylGroupOfFixedPoints hσ hw h⟩
  obtain ⟨g, hg⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mp h
  obtain ⟨n, w, hw, hwf, hn⟩ := exists_conjugatesBy_mul_mapDomain_mul_inv_eq hπ hσ hψf hψ hg
  have hwW := hW w ((mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr ⟨n, hw⟩) hwf
  -- `n` is the product of a point `u` of the torus and a point `m` fixed by `σ`.
  obtain ⟨m, hm, hmw⟩ := mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy.mp hwW
  obtain ⟨s, hs⟩ := (π.mem_levi_cocharacter_iff_mem_range hπ hψ).mp
    ((hw.mul hmw.inv).mem_levi (ψ := ψ) (by ext; simp))
  obtain ⟨u, rfl⟩ := pointsMulEquiv.symm.surjective s
  obtain rfl : π.mapDomain (pointsMulEquiv.symm u) * m = n := by rw [hs, inv_mul_cancel_right]
  rw [hmw.mul_mul_mapDomain_mul_inv hσ hm] at hn
  have := pointsMulEquiv.symm.injective (mapDomain_injective_of_surjective π hπ hn)
  exact ⟨w, hwW, fun x hx ↦ by simp [← this, mem_fixedSubgroup.mp hx]⟩

/-- **Different orbits have different twisted conjugacy classes**, under the hypotheses of
`BialgHom.mk_mapDomain_eq_mk_mapDomain_iff`. -/
theorem twistedConjClassOfOrbit_injective
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π) (hψf : ψ.comp f = ψ)
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hW : ∀ w ∈ weylGroup π hπ, (w : X →* X).comp f = f.comp (w : X →* X) →
      w ∈ weylGroupOfFixedPoints σ π) :
    Function.Injective (twistedConjClassOfOrbit hπ hσ) := by
  intro O O' h
  obtain ⟨θ, rfl⟩ := Quotient.mk''_surjective O
  obtain ⟨θ', rfl⟩ := Quotient.mk''_surjective O'
  obtain ⟨χ, rfl⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (fixedSubgroup f).subtype_injective θ
  obtain ⟨χ', rfl⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (fixedSubgroup f).subtype_injective θ'
  rw [twistedConjClassOfOrbit_mk, twistedConjClassOfOrbit_mk,
    mk_mapDomain_eq_mk_mapDomain_iff hπ hσ hψf hψ hW] at h
  obtain ⟨w, hw, h⟩ := h
  refine CrossedCocycle.affineOrbits_mk_eq_mk_iff.mpr ⟨⟨w, hw⟩⁻¹, MonoidHom.ext fun x ↦ ?_⟩
  simp [h x x.property, ← map_inv, ← MulAut.inv_def]

end Field

end BialgHom
