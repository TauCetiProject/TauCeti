/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import TauCeti.RingTheory.Polynomial.Factors
public import TauCeti.RingTheory.PowerBasis
public import TauCeti.Algebra.GroupAction.AlgHom
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.GroupAction.PermutationRepresentation
import TauCeti.GroupTheory.Perm.Recognition

/-!
# Galois orbits on the roots of a polynomial

Let `p` be a polynomial over a field `F` and let `E` be an extension in which `p` splits. The
Galois group `Polynomial.Gal p` acts on `p.rootSet E`, and this file identifies the orbits of
that action with the monic irreducible factors of `p`.

The invariant that separates the orbits is the minimal polynomial: two roots lie in the same
orbit exactly when they have the same minimal polynomial over `F`, so the orbit of a root is the
whole root set of its minimal polynomial. When `p` is nonzero, passing to the orbit quotient
turns this into a bijection with the distinct monic irreducible factors of `p`, that is, with
the members of `Polynomial.Factors p`.

The dictionary also identifies transitivity of the root action with irreducibility for a
separable polynomial of positive degree, and in general with `p` being a unit times a power of one
irreducible polynomial, together with the relative form of the separable case: inside a normal
extension, irreducibility over an intermediate field is transitivity of the subgroup fixing that
field. It records the same descriptions for the action inside the splitting field itself, where an
irreducible polynomial acts transitively.

For the intrinsic action, this file also records the evaluation rule on the splitting field and
the instances identifying `Polynomial.Gal p` as a Galois group for that field over the base.

## Main results

* `Polynomial.Gal.galActionHom_eq_permCongr`: the root permutations in two splitting extensions
  correspond under `Polynomial.Gal.rootsEquivRoots`.
* `Polynomial.Gal.map_range_galActionHom`: the Galois image in one splitting extension is the
  transport of the Galois image in another.
* `TauCeti.mem_orbit_iff_minpoly_eq`: two roots of `p` are in the same Galois orbit exactly when
  their minimal polynomials agree.
* `TauCeti.image_val_orbit_eq_rootSet_minpoly`: read inside `E`, the orbit of a root is the root
  set of its minimal polynomial.
* `TauCeti.natCard_orbit_eq_natDegree_minpoly`: when the corresponding minimal polynomial is
  separable, an orbit has as many elements as its degree.
* `TauCeti.isPretransitive_iff_irreducible`: for separable `p` of positive degree, transitivity
  of the root action is equivalent to irreducibility of `p`.
* `TauCeti.isPretransitive_range_galActionHom`: the Galois image of an irreducible polynomial,
  as a group of permutations of the roots, is transitive.
* `TauCeti.isPretransitive_gal_rootSet_of_isPretransitive_algEquiv`: in any splitting extension
  `E`, if the automorphism group `Gal(E/F)` is transitive on the roots, then so is `p.Gal`.
* `TauCeti.isPretransitive_algEquiv_rootSet_iff_gal`: in a normal splitting extension `E`, the
  automorphism group `Gal(E/F)` is transitive on the roots exactly when `p.Gal` is.
* `TauCeti.exists_algEquiv_apply_rootSet_numbering_eq_numbering_finRotate`: in a normal splitting
  extension, the roots of a separable irreducible polynomial of prime degree `n` can be numbered so
  that some automorphism acts on them as the rotation `finRotate n`.
* `TauCeti.irreducible_of_map_eq_prod_X_sub_C_of_cycle`: a polynomial whose linear factors over an
  extension are those of distinct elements cycled by an automorphism is irreducible.
* `TauCeti.irreducible_map_iff_isPretransitive_fixingSubgroup`: in a normal splitting extension
  `E`, a separable `p` stays irreducible over an intermediate field `K` exactly when the
  automorphisms fixing `K` act transitively on the roots.
* `TauCeti.mem_orbit_iff_minpoly_eq_splittingField`,
  `TauCeti.image_val_orbit_eq_rootSet_minpoly_splittingField`,
  `TauCeti.natCard_orbit_eq_natDegree_minpoly_splittingField`: the same three descriptions of an
  orbit for the intrinsic action on the roots in the splitting field.
* `Polynomial.Gal.galActionAux_isPretransitive`: inside the splitting field, an irreducible
  polynomial has a transitive root action.
* `Polynomial.Gal.galActionAux_isPretransitive_of_dvd_pow`: the same for every divisor of a
  power of an irreducible polynomial, separable or not.
* `TauCeti.rootSetEquivOrbit`: identify the intrinsic root action of an irreducible polynomial
  with the orbit of a chosen root in its splitting field.
* `Polynomial.Gal.smul_eq_apply`: the action on the splitting field is evaluation.
* `TauCeti.galIsGaloisGroup`: `Polynomial.Gal p` is a Galois group for its splitting field.
* `TauCeti.orbitQuotientEquivFactors`: the orbit quotient is in bijection with the
  monic irreducible factors of `p`, the orbit of a root going to its minimal polynomial.
* `TauCeti.natCard_orbit_eq_natDegree_factor`: along that bijection, a separable
  factor has as many roots in the matching orbit as its degree.
* `TauCeti.isPretransitive_iff_exists_associated_pow` and
  `Polynomial.Gal.galActionAux_isPretransitive_iff_exists_associated_pow`: without separability,
  a nonzero `p` has a transitive root action exactly when it is a unit times a power of one
  irreducible polynomial, equivalently (`TauCeti.isPretransitive_iff_subsingleton_factors`,
  `Polynomial.Gal.galActionAux_isPretransitive_iff_subsingleton_factors`) when it has at most one
  monic irreducible factor.
-/

public section

open Polynomial

namespace TauCeti

universe u v w

variable {F : Type u} [Field F] {p : F[X]} (E : Type v) [Field E] [Algebra F E]
  [Fact ((p.map (algebraMap F E)).Splits)]

/-! ## The minimal polynomial as an invariant of a root -/

/- The comparison proofs transport roots using Mathlib's `Polynomial.Gal.rootsEquivRootsAux`
and apply `Normal.minpoly_eq_iff_mem_orbit` in the splitting field. -/

-- The minimal polynomial is unchanged by the comparison map from the splitting field.
private theorem minpoly_rootsEquivRootsAux (z : p.rootSet p.SplittingField) :
    minpoly F ((Gal.rootsEquivRootsAux p E z : p.rootSet E) : E)
      = minpoly F (z : p.SplittingField) :=
  minpoly.algHom_eq (IsScalarTower.toAlgHom F p.SplittingField E)
    (algebraMap p.SplittingField E).injective _

-- The inverse form of `minpoly_rootsEquivRootsAux`.
private theorem minpoly_rootsEquivRootsAux_symm (x : p.rootSet E) :
    minpoly F (((Gal.rootsEquivRootsAux p E).symm x : p.rootSet p.SplittingField) :
      p.SplittingField) = minpoly F (x : E) := by
  conv_rhs => rw [← Equiv.apply_symm_apply (Gal.rootsEquivRootsAux p E) x]
  exact (minpoly_rootsEquivRootsAux E _).symm

/-- The minimal polynomial of a root of `p` does not depend on the splitting extension in which
the root is read: it is preserved by the Galois-equivariant comparison of two root sets. -/
@[simp]
theorem minpoly_rootsEquivRoots (E' : Type w) [Field E'] [Algebra F E']
    [Fact ((p.map (algebraMap F E')).Splits)] (x : p.rootSet E) :
    minpoly F ((Gal.rootsEquivRoots p E E' x : p.rootSet E') : E') = minpoly F (x : E) :=
  (minpoly_rootsEquivRootsAux E' _).trans (minpoly_rootsEquivRootsAux_symm E x)

variable (p) in
/-- The permutation of the roots in one splitting extension induced by a Galois automorphism is
the transport, along `Polynomial.Gal.rootsEquivRoots`, of the permutation it induces in another.
So any invariant of permutations that is preserved by relabelling, such as the cycle type, does
not depend on the splitting extension in which the roots are read. -/
theorem _root_.Polynomial.Gal.galActionHom_eq_permCongr (E' : Type w) [Field E'] [Algebra F E']
    [Fact ((p.map (algebraMap F E')).Splits)] (g : p.Gal) :
    Gal.galActionHom p E' g = (Gal.rootsEquivRoots p E E').permCongr (Gal.galActionHom p E g) := by
  ext x
  simp only [Gal.galActionHom, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    Equiv.permCongr_apply, ← Gal.smul_rootsEquivRoots, Equiv.apply_symm_apply]

variable (p) in
/-- Transporting the Galois image in one splitting extension along
`Polynomial.Gal.rootsEquivRoots` gives the Galois image in the other. -/
theorem _root_.Polynomial.Gal.map_range_galActionHom (E' : Type w) [Field E'] [Algebra F E']
    [Fact ((p.map (algebraMap F E')).Splits)] :
    (Gal.galActionHom p E).range.map (Gal.rootsEquivRoots p E E').permCongrHom.toMonoidHom =
      (Gal.galActionHom p E').range := by
  simp only [MonoidHom.map_range]
  congr 1
  ext g x
  rw [MonoidHom.comp_apply, Gal.galActionHom_eq_permCongr p E E' g]
  simp only [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]

/-- Evaluating an algebra map on a power basis generator intertwines postcomposition by
an automorphism of a splitting extension with the action of its restriction on the roots. -/
@[simp]
theorem _root_.PowerBasis.liftEquivRootSet_smul {K : Type*} [Ring K] [Algebra F K]
    (pb : PowerBasis F K) (E : Type*) [Field E] [Algebra F E]
    [Fact (((minpoly F pb.gen).map (algebraMap F E)).Splits)] (σ : Gal(E/F)) (φ : K →ₐ[F] E) :
    pb.liftEquivRootSet E (σ • φ) =
      Gal.restrict (minpoly F pb.gen) E σ • pb.liftEquivRootSet E φ := by
  apply Subtype.ext
  simp

open Equiv MulAction in
/-- Evaluating algebra maps on a power basis generator identifies the permutation image
of the automorphisms of a normal splitting extension with the Galois image on the roots
of the generator's minimal polynomial. -/
theorem _root_.PowerBasis.map_range_toPermHom_liftEquivRootSet {K : Type*} [Ring K] [Algebra F K]
    (pb : PowerBasis F K) (E : Type*) [Field E] [Algebra F E] [Normal F E]
    [Fact (((minpoly F pb.gen).map (algebraMap F E)).Splits)] :
    (toPermHom Gal(E/F) (K →ₐ[F] E)).range.map (pb.liftEquivRootSet E).permCongrHom.toMonoidHom =
      (Gal.galActionHom (minpoly F pb.gen) E).range := by
  let q := minpoly F pb.gen
  have hcomp : permutationRepresentation (G := Gal(E/F)) (pb.liftEquivRootSet E) =
      (Gal.galActionHom q E).comp (Gal.restrict q E) := by
    apply permutationRepresentation_eq_of_map_smul
    intro σ φ
    rw [MonoidHom.comp_apply, Gal.galActionHom, toPermHom_apply, toPerm_apply,
      pb.liftEquivRootSet_smul]
  rw [← range_permutationRepresentation, hcomp, MonoidHom.range_comp_of_surjective _ _
    (Gal.restrict_surjective q E)]

/-- Two roots of `p` lie in the same Galois orbit exactly when their minimal polynomials over the
base field agree. -/
@[simp]
theorem mem_orbit_iff_minpoly_eq {x y : p.rootSet E} :
    x ∈ MulAction.orbit p.Gal y ↔ minpoly F (x : E) = minpoly F (y : E) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← minpoly_rootsEquivRootsAux_symm E (g • y), ← minpoly_rootsEquivRootsAux_symm E y]
    have hg : (Gal.rootsEquivRootsAux p E).symm (g • y)
        = g • (Gal.rootsEquivRootsAux p E).symm y := by
      rw [Gal.smul_def, Equiv.symm_apply_apply]
    rw [hg]
    exact minpoly.algEquiv_eq g _
  · intro h
    rw [← minpoly_rootsEquivRootsAux_symm E x, ← minpoly_rootsEquivRootsAux_symm E y] at h
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField).mp h
    exact ⟨g, (Gal.rootsEquivRootsAux p E).eq_symm_apply.mp (Subtype.ext hg)⟩

/-! ## The orbit of a root -/

/- The two descriptions of an orbit below use nothing about the action beyond its orbits being
the fibres of `minpoly F`, so they are proved once for an arbitrary action of `p.Gal` on a root
set and then applied twice: to `Polynomial.Gal.galAction` on a general splitting extension here,
and to `Polynomial.Gal.galActionAux` on the splitting field itself in the section on the action
inside the splitting field below. -/

-- The preimage description, from the minimal polynomial as an orbit invariant.
private theorem orbit_eq_preimage_rootSet_minpoly_aux {L : Type w} [Field L] [Algebra F L]
    [MulAction p.Gal (p.rootSet L)]
    (horbit : ∀ x y : p.rootSet L,
      x ∈ MulAction.orbit p.Gal y ↔ minpoly F (x : L) = minpoly F (y : L))
    (x : p.rootSet L) :
    MulAction.orbit p.Gal x = Subtype.val ⁻¹' (minpoly F (x : L)).rootSet L := by
  have hint : IsIntegral F (x : L) := (isAlgebraic_of_mem_rootSet x.property).isIntegral
  ext y
  rw [Set.mem_preimage, (minpoly.monic hint).mem_rootSet, horbit y x, eq_comm,
    minpoly.eq_iff_aeval_minpoly_eq_zero hint]

-- The image description, from the preimage one and `minpoly F x ∣ p`.
private theorem image_val_orbit_eq_rootSet_minpoly_aux {L : Type w} [Field L] [Algebra F L]
    [MulAction p.Gal (p.rootSet L)]
    (horbit : ∀ x y : p.rootSet L,
      x ∈ MulAction.orbit p.Gal y ↔ minpoly F (x : L) = minpoly F (y : L))
    (x : p.rootSet L) :
    Subtype.val '' MulAction.orbit p.Gal x = (minpoly F (x : L)).rootSet L := by
  have hdvd : minpoly F (x : L) ∣ p := minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.property)
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (orbit_eq_preimage_rootSet_minpoly_aux horbit x).le hy
  · have hzp : z ∈ p.rootSet L := mem_rootSet.mpr ⟨ne_zero_of_mem_rootSet x.property,
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (aeval_eq_zero_of_mem_rootSet hz)⟩
    exact ⟨⟨z, hzp⟩, (orbit_eq_preimage_rootSet_minpoly_aux horbit x).ge hz, rfl⟩

/-- The orbit of a root of `p` consists of the roots of its minimal polynomial. -/
theorem orbit_eq_preimage_rootSet_minpoly (x : p.rootSet E) :
    MulAction.orbit p.Gal x = Subtype.val ⁻¹' (minpoly F (x : E)).rootSet E :=
  orbit_eq_preimage_rootSet_minpoly_aux (fun _ _ => mem_orbit_iff_minpoly_eq E) x

/-- Read inside the ambient field, the orbit of a root of `p` is exactly the root set of its
minimal polynomial. -/
@[simp]
theorem image_val_orbit_eq_rootSet_minpoly (x : p.rootSet E) :
    Subtype.val '' MulAction.orbit p.Gal x = (minpoly F (x : E)).rootSet E :=
  image_val_orbit_eq_rootSet_minpoly_aux (fun _ _ => mem_orbit_iff_minpoly_eq E) x

/-- When the minimal polynomial of a root is separable, its orbit has as many elements as the
degree of that minimal polynomial. -/
theorem natCard_orbit_eq_natDegree_minpoly (x : p.rootSet E)
    (hsep : (minpoly F (x : E)).Separable) :
    Nat.card (MulAction.orbit p.Gal x) = (minpoly F (x : E)).natDegree := by
  have hdvd : minpoly F (x : E) ∣ p := minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.property)
  have hsplits : ((minpoly F (x : E)).map (algebraMap F E)).Splits :=
    (Fact.out (p := ((p.map (algebraMap F E)).Splits))).of_dvd
      (by simpa using ne_zero_of_mem_rootSet x.property) (Polynomial.map_dvd _ hdvd)
  rw [Nat.card_congr (Equiv.Set.image _ _ Subtype.val_injective),
    image_val_orbit_eq_rootSet_minpoly, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hsep hsplits]

/-! ## Transitivity and irreducibility -/

/-- For a separable polynomial of positive degree, the Galois action on the roots in a splitting
extension is transitive exactly when the polynomial is irreducible.

Separability cannot be dropped: over `ℚ` the polynomial `(X ^ 2 - 2) ^ 2` is reducible, yet its
Galois group acts transitively on its two distinct roots
(`TauCeti.isPretransitive_gal_X_sq_sub_two_sq`). Without separability the forward
implication only says that `p` is a unit times a power of one irreducible polynomial
(`TauCeti.isPretransitive_iff_exists_associated_pow`). -/
theorem isPretransitive_iff_irreducible (hsep : p.Separable) (hdeg : 0 < p.natDegree) :
    MulAction.IsPretransitive p.Gal (p.rootSet E) ↔ Irreducible p := by
  refine ⟨fun h => ?_, fun h => Gal.galAction_isPretransitive p E h⟩
  have hcard : Fintype.card (p.rootSet E) = p.natDegree := card_rootSet_eq_natDegree hsep Fact.out
  obtain ⟨x⟩ : Nonempty (p.rootSet E) := Fintype.card_pos_iff.mp (by omega)
  have hp0 : p ≠ 0 := ne_zero_of_mem_rootSet x.property
  have hint : IsIntegral F (x : E) := (isAlgebraic_of_mem_rootSet x.property).isIntegral
  have hdvd : minpoly F (x : E) ∣ p := minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.property)
  have hdegle : p.natDegree ≤ (minpoly F (x : E)).natDegree := by
    rw [← natCard_orbit_eq_natDegree_minpoly E x (hsep.of_dvd hdvd), MulAction.orbit_eq_univ]
    simp [Nat.card_eq_fintype_card, hcard]
  have hunit : IsUnit (C p.leadingCoeff) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0))
  rw [eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hdvd hdegle,
    irreducible_isUnit_mul hunit]
  exact minpoly.irreducible hint

/-- The Galois image of an irreducible polynomial, as a group of permutations of its roots in a
splitting extension, acts transitively. -/
theorem isPretransitive_range_galActionHom (hp : Irreducible p) :
    MulAction.IsPretransitive (Gal.galActionHom p E).range (p.rootSet E) := by
  rw [Gal.galActionHom, MulAction.isPretransitive_range_toPermHom_iff]
  exact Gal.galAction_isPretransitive p E hp

/-- If the automorphism group `Gal(E/F)` of an extension `E` in which `p` splits acts
transitively on the roots of `p` in `E`, then so does the Galois group `p.Gal`. No normality is
needed, since the action of `Gal(E/F)` factors through the restriction
`Polynomial.Gal.restrict p E`. For the converse, which needs `E` normal, see
`TauCeti.isPretransitive_algEquiv_rootSet_iff_gal`. -/
theorem isPretransitive_gal_rootSet_of_isPretransitive_algEquiv
    (h : MulAction.IsPretransitive Gal(E/F) (p.rootSet E)) :
    MulAction.IsPretransitive p.Gal (p.rootSet E) :=
  -- The identity of `p.rootSet E` is equivariant along `Polynomial.Gal.restrict p E`.
  h.of_surjective_map (φ := Gal.restrict p E) (f := ⟨id, fun g x ↦ Subtype.ext <| by simp⟩)
    Function.surjective_id

/-- In a normal extension `E` in which `p` splits, the automorphism group `Gal(E/F)` acts
transitively on the roots of `p` in `E` exactly when the Galois group `p.Gal` does. This lets
transitivity criteria stated for `p.Gal`, such as `TauCeti.isPretransitive_iff_irreducible`, be
used for `Gal(E/F)`. The forward implication holds without normality; it is
`TauCeti.isPretransitive_gal_rootSet_of_isPretransitive_algEquiv`.

Normality cannot be dropped: for `p = X ^ 2 - 2` over `ℚ` and `E = ℚ(α)` with `α` the real fourth
root of `2`, both automorphisms of `E` fix `α ^ 2 = √2`, so `Gal(E/ℚ)` fixes each root of `p`,
whereas `p.Gal` swaps them. -/
theorem isPretransitive_algEquiv_rootSet_iff_gal [Normal F E] :
    MulAction.IsPretransitive Gal(E/F) (p.rootSet E) ↔
      MulAction.IsPretransitive p.Gal (p.rootSet E) := by
  refine ⟨isPretransitive_gal_rootSet_of_isPretransitive_algEquiv E, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  -- Conversely, an element of `p.Gal` moving `x` to `y` lifts along the surjective restriction.
  obtain ⟨g, rfl⟩ := h.exists_smul_eq x y
  obtain ⟨σ, rfl⟩ := Gal.restrict_surjective p E g
  exact ⟨σ, Subtype.ext <| by simp⟩

/-- **A Galois automorphism rotating the roots of a prime-degree polynomial.** Let `E` be a normal
extension of `F` in which a separable irreducible polynomial `p` of prime degree `n` splits. Then
the roots of `p` in `E` can be numbered by `Fin n` so that some automorphism of `E` over `F` acts on
them as the rotation `finRotate n`, that is `a ↦ a + 1`: the transitive Galois image contains a
full cycle by Cauchy's theorem, and a full cycle is conjugate to the rotation. -/
theorem exists_algEquiv_apply_rootSet_numbering_eq_numbering_finRotate [Normal F E]
    (hsep : p.Separable) (hirr : Irreducible p) {n : ℕ} (hdeg : p.natDegree = n) (hn : n.Prime) :
    ∃ (e : p.rootSet E ≃ Fin n) (g : E ≃ₐ[F] E), ∀ i, g (e.symm i) = e.symm (finRotate n i) := by
  classical
  have hcard : Fintype.card (p.rootSet E) = n := hdeg ▸ card_rootSet_eq_natDegree hsep Fact.out
  -- A transitive group of prime degree contains a full cycle `c`, which lifts to `Gal(E/F)`.
  obtain ⟨c, hc, hcyc, hsupp⟩ := exists_isCycle_mem_of_isPretransitive_of_prime_card
    (isPretransitive_range_galActionHom E hirr) (hcard ▸ hn)
  obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.mp hc
  obtain ⟨g, rfl⟩ := Gal.restrict_surjective p E σ
  -- Read through any numbering, `c` has cycle type `{n}`, so it is conjugate to the rotation.
  obtain ⟨e₀⟩ : Nonempty (p.rootSet E ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcard⟩
  obtain ⟨τ, hτ⟩ := isConj_iff.mp <| (Equiv.Perm.isConj_iff_cycleType_eq
      (σ := e₀.permCongr (Gal.galActionHom p E (Gal.restrict p E g))) (τ := finRotate n)).mpr <| by
    rw [Equiv.Perm.cycleType_permCongr, hcyc.cycleType, hsupp, Finset.card_univ, hcard,
      cycleType_finRotate_of_le hn.two_le]
  refine ⟨e₀.trans τ, g, fun i => ?_⟩
  rw [← hτ]
  simp [Equiv.permCongr_apply, Equiv.Perm.inv_def, Gal.galActionHom_restrict]

variable {E} in
open Fin.NatCast in
/-- **Irreducibility from a cycle of roots.** Let `q` be a polynomial over `F` whose image over an
extension `E` is the product of the linear factors `X - C (u k)` of an injective family `u` indexed
by `Fin (n + 1)`, and let an automorphism `g` of `E` over `F` cycle that family,
`g (u k) = u (k + 1)`. Then `q` is irreducible: its roots are distinct, and the powers of `g` act
transitively on them. -/
theorem irreducible_of_map_eq_prod_X_sub_C_of_cycle {q : F[X]} {n : ℕ} {u : Fin (n + 1) → E}
    (g : E ≃ₐ[F] E) (hinj : Function.Injective u) (hu : ∀ k, g (u k) = u (k + 1))
    (hq : q.map (algebraMap F E) = ∏ k, (X - C (u k))) : Irreducible q := by
  have : Fact ((q.map (algebraMap F E)).Splits) := ⟨hq ▸ Splits.prod fun k _ => Splits.X_sub_C _⟩
  have hsep : q.Separable := (separable_map _).1 (hq ▸ separable_prod_X_sub_C_iff.2 hinj)
  have hdeg : 0 < q.natDegree := by
    rw [← natDegree_map (algebraMap F E), hq,
      natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp
  -- Every root is some `u k`, and `g ^ m` moves `u k` to `u (k + m)`.
  have hroot : ∀ y ∈ q.rootSet E, ∃ k, u k = y := fun y hy => by
    have hy := aeval_eq_zero_of_mem_rootSet hy
    rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod, Finset.prod_eq_zero_iff] at hy
    obtain ⟨k, -, hk⟩ := hy
    exact ⟨k, (sub_eq_zero.1 (by simpa using hk)).symm⟩
  have hpow : ∀ (m : ℕ) k, (g ^ m) (u k) = u (k + m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro k; rw [pow_succ', AlgEquiv.mul_apply, ih, hu, Nat.cast_succ, add_assoc]
  refine (isPretransitive_iff_irreducible E hsep hdeg).1 <|
    isPretransitive_gal_rootSet_of_isPretransitive_algEquiv E ⟨fun y z => ?_⟩
  obtain ⟨i, hi⟩ := hroot y y.property
  obtain ⟨j, hj⟩ := hroot z z.property
  refine ⟨g ^ (j - i).val, Subtype.ext ?_⟩
  simp [← hi, ← hj, hpow]

/-- **Irreducibility over an intermediate field.** Let `E` be a normal extension of `F` in which a
separable polynomial `p` of positive degree splits, and let `K` be an intermediate field. Then `p`
stays irreducible over `K` exactly when the automorphisms of `E` fixing `K` act transitively on the
roots of `p` in `E`. -/
theorem irreducible_map_iff_isPretransitive_fixingSubgroup [Normal F E]
    (K : IntermediateField F E) (hsep : p.Separable) (hdeg : 0 < p.natDegree) :
    Irreducible (p.map (algebraMap F K)) ↔
      MulAction.IsPretransitive K.fixingSubgroup (p.rootSet E) := by
  have : Fact (((p.map (algebraMap F K)).map (algebraMap K E)).Splits) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    infer_instance
  have : Normal K E := Normal.tower_top_of_normal F K E
  rw [← isPretransitive_iff_irreducible (p := p.map (algebraMap F K)) E hsep.map
    (by rwa [natDegree_map]), ← isPretransitive_algEquiv_rootSet_iff_gal]
  -- The roots of `p` over `F` and over `K` are the same subset of `E`.
  let g : p.rootSet E ≃ (p.map (algebraMap F K)).rootSet E :=
    Equiv.subtypeEquivProp (congrArg (fun s x ↦ x ∈ s) (rootSet_map E K p).symm)
  -- `fixingSubgroupEquiv` preserves the underlying function of an automorphism, and `g`
  -- preserves the underlying root, so both sides of equivariance reduce to `⟨σ x, _⟩`.
  exact (MulAction.isPretransitive_congr (φ := K.fixingSubgroupEquiv)
    (f := ⟨g, fun _ _ ↦ rfl⟩) K.fixingSubgroupEquiv.surjective g.bijective).symm

/-! ## The action inside the splitting field -/

/- The results below are about `p.rootSet p.SplittingField` carrying Mathlib's
`Polynomial.Gal.galActionAux`, the intrinsic action for which `↑(g • x)` is literally `g ↑x`.
That is not the instance `E := p.SplittingField` gives the results above: those use
`Polynomial.Gal.galAction`, the transport of `galActionAux` along `Gal.rootsEquivRoots`, which
goes through the `Algebra p.SplittingField p.SplittingField` instance built from
`IsSplittingField.lift` rather than through the identity. So no `Fact` instance is introduced
here; the orbit descriptions are obtained by feeding the intrinsic orbit criterion to the same
proofs as above, and transitivity is proved directly rather than read off
`TauCeti.isPretransitive_iff_irreducible` or `Polynomial.Gal.galAction_isPretransitive`. -/

/-- The action of the polynomial Galois group on its splitting field is evaluation. -/
@[simp]
theorem _root_.Polynomial.Gal.smul_eq_apply (g : p.Gal) (y : p.SplittingField) : g • y = g y :=
  rfl

/-- The Galois action on the splitting field commutes with the scalar action of the base field.

This is Mathlib's `AlgEquiv.apply_smulCommClass'` for
`p.SplittingField ≃ₐ[F] p.SplittingField`; `Polynomial.Gal p` is a distinct type carrying the
derived action, so the instance is transported here. -/
instance galSMulCommClass : SMulCommClass p.Gal F p.SplittingField :=
  inferInstanceAs (SMulCommClass (p.SplittingField ≃ₐ[F] p.SplittingField) F p.SplittingField)

/-- **`Polynomial.Gal p` is a Galois group for `L/F`**, where `L = p.SplittingField`: it acts
faithfully on `L` with fixed field `F`.

Mathlib's `IsGaloisGroup.of_isGalois` says this for `Gal(L/F)`, but `Polynomial.Gal p` is a
distinct type with its own action, so the instance is restated here; it is what makes the
`IsGaloisGroup` form of the Galois correspondence, and the fixed-field lemmas that come with it,
apply to the polynomial Galois group. -/
instance galIsGaloisGroup [IsGalois F p.SplittingField] :
    IsGaloisGroup p.Gal F p.SplittingField :=
  inferInstanceAs (IsGaloisGroup (p.SplittingField ≃ₐ[F] p.SplittingField) F p.SplittingField)

/-- The Galois action on the roots in the splitting field is the action by evaluation. -/
@[simp]
theorem _root_.Polynomial.Gal.coe_smul (g : p.Gal) (x : p.rootSet p.SplittingField) :
    ((g • x : p.rootSet p.SplittingField) : p.SplittingField) = g x :=
  rfl

/-- Two roots of `p` in the splitting field lie in the same Galois orbit exactly when their
minimal polynomials over the base field agree.

This is `TauCeti.mem_orbit_iff_minpoly_eq` for the intrinsic action; see the note above for why
that instance is not the one the general statement carries. -/
@[simp]
theorem mem_orbit_iff_minpoly_eq_splittingField {x y : p.rootSet p.SplittingField} :
    x ∈ MulAction.orbit p.Gal y ↔
      minpoly F (x : p.SplittingField) = minpoly F (y : p.SplittingField) := by
  rw [Normal.minpoly_eq_iff_mem_orbit p.SplittingField]
  exact ⟨fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩, fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

/-- The orbit of a root of `p` in the splitting field consists of the roots of its minimal
polynomial.

This is `TauCeti.orbit_eq_preimage_rootSet_minpoly` for the intrinsic action. -/
theorem orbit_eq_preimage_rootSet_minpoly_splittingField (x : p.rootSet p.SplittingField) :
    MulAction.orbit p.Gal x =
      Subtype.val ⁻¹' (minpoly F (x : p.SplittingField)).rootSet p.SplittingField :=
  orbit_eq_preimage_rootSet_minpoly_aux (fun _ _ => mem_orbit_iff_minpoly_eq_splittingField) x

/-- Read inside the splitting field, the orbit of a root of `p` is exactly the root set of its
minimal polynomial.

This is `TauCeti.image_val_orbit_eq_rootSet_minpoly` for the intrinsic action. -/
@[simp]
theorem image_val_orbit_eq_rootSet_minpoly_splittingField (x : p.rootSet p.SplittingField) :
    Subtype.val '' MulAction.orbit p.Gal x =
      (minpoly F (x : p.SplittingField)).rootSet p.SplittingField :=
  image_val_orbit_eq_rootSet_minpoly_aux (fun _ _ => mem_orbit_iff_minpoly_eq_splittingField) x

/-- When the minimal polynomial of a root is separable, its orbit in the splitting field has as
many elements as the degree of that minimal polynomial.

This is `TauCeti.natCard_orbit_eq_natDegree_minpoly` for the intrinsic action. -/
theorem natCard_orbit_eq_natDegree_minpoly_splittingField (x : p.rootSet p.SplittingField)
    (hsep : (minpoly F (x : p.SplittingField)).Separable) :
    Nat.card (MulAction.orbit p.Gal x) = (minpoly F (x : p.SplittingField)).natDegree := by
  rw [Nat.card_congr (Equiv.Set.image _ _ Subtype.val_injective),
    image_val_orbit_eq_rootSet_minpoly_splittingField, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hsep
      (Normal.splits (SplittingField.instNormal p) (x : p.SplittingField))]

/-- **The root action of a divisor of a power of an irreducible polynomial is transitive.** If
`p ∣ q ^ n` with `q` irreducible, every root of `p` in its splitting field is a root of `q`, so all
of them have the same minimal polynomial and lie in one Galois orbit.

Without separability, transitivity therefore does not force irreducibility: `(X ^ 2 - 2) ^ 2` is
the witness over `ℚ` (`TauCeti.isPretransitive_gal_X_sq_sub_two_sq`). -/
theorem _root_.Polynomial.Gal.galActionAux_isPretransitive_of_dvd_pow {q : F[X]}
    (hq : Irreducible q) {n : ℕ} (hpq : p ∣ q ^ n) :
    MulAction.IsPretransitive p.Gal (p.rootSet p.SplittingField) := by
  have hroot (x : p.rootSet p.SplittingField) : aeval (x : p.SplittingField) q = 0 :=
    eq_zero_of_pow_eq_zero (n := n) <| by
      rw [← map_pow]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero hpq (aeval_eq_zero_of_mem_rootSet x.property)
  refine ⟨fun x y => ?_⟩
  have hx := minpoly.eq_of_irreducible hq (hroot x)
  have hy := minpoly.eq_of_irreducible hq (hroot y)
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField).mp (hy.symm.trans hx)
  exact ⟨g, Subtype.ext hg⟩

/-- **The root action of an irreducible polynomial is transitive.**

This is `Polynomial.Gal.galAction_isPretransitive` for the intrinsic action on the roots in the
splitting field; see the note above for why that instance is not the one Mathlib's statement
carries. -/
theorem _root_.Polynomial.Gal.galActionAux_isPretransitive (hp : Irreducible p) :
    MulAction.IsPretransitive p.Gal (p.rootSet p.SplittingField) :=
  Gal.galActionAux_isPretransitive_of_dvd_pow hp (n := 1) (by rw [pow_one])

/-- The roots of an irreducible polynomial in its splitting field are identified with the orbit
of a chosen root, preserving the underlying field element. -/
noncomputable def rootSetEquivOrbit (hp : Irreducible p) {α : p.SplittingField}
    (hα : α ∈ p.rootSet p.SplittingField) : p.rootSet p.SplittingField ≃ MulAction.orbit p.Gal α :=
  Set.equivOfEq (by
    ext β
    constructor
    · intro hβ
      obtain ⟨g, hg⟩ := (Gal.galActionAux_isPretransitive hp).exists_smul_eq
        (⟨α, hα⟩ : p.rootSet p.SplittingField) ⟨β, hβ⟩
      exact ⟨g, congrArg Subtype.val hg⟩
    · rintro ⟨g, rfl⟩
      exact smul_mem_rootSet g hα)

/-- The root-to-orbit identification preserves the underlying field element. -/
@[simp]
theorem coe_rootSetEquivOrbit_apply (hp : Irreducible p) {α : p.SplittingField}
    (hα : α ∈ p.rootSet p.SplittingField) (y : p.rootSet p.SplittingField) :
    (rootSetEquivOrbit hp hα y : p.SplittingField) = y := by
  unfold rootSetEquivOrbit
  rfl

/-- The inverse orbit-to-root identification preserves the underlying field element. -/
@[simp]
theorem coe_rootSetEquivOrbit_symm_apply (hp : Irreducible p) {α : p.SplittingField}
    (hα : α ∈ p.rootSet p.SplittingField) (y : MulAction.orbit p.Gal α) :
    ((rootSetEquivOrbit hp hα).symm y : p.SplittingField) = y := by
  unfold rootSetEquivOrbit
  rfl

/-- The identification of the roots with the orbit of a chosen root is equivariant. -/
@[simp]
theorem rootSetEquivOrbit_smul (hp : Irreducible p) {α : p.SplittingField}
    (hα : α ∈ p.rootSet p.SplittingField) (g : p.Gal) (y : p.rootSet p.SplittingField) :
    rootSetEquivOrbit hp hα (g • y) = g • rootSetEquivOrbit hp hα y := by
  apply Subtype.ext
  simp only [coe_rootSetEquivOrbit_apply, Gal.coe_smul, MulAction.orbit.coe_smul]
  rfl

/-- The root-to-orbit identification as an equivariant map. -/
noncomputable def rootSetToOrbit (hp : Irreducible p) {α : p.SplittingField}
    (hα : α ∈ p.rootSet p.SplittingField) :
    p.rootSet p.SplittingField →[p.Gal] MulAction.orbit p.Gal α :=
  { toFun := rootSetEquivOrbit hp hα
    map_smul' := rootSetEquivOrbit_smul hp hα }

/-- The equivariant root-to-orbit map has the root-to-orbit equivalence as its underlying map. -/
@[simp]
theorem coe_rootSetToOrbit (hp : Irreducible p) {α : p.SplittingField}
    (hα : α ∈ p.rootSet p.SplittingField) :
    (rootSetToOrbit hp hα : p.rootSet p.SplittingField → MulAction.orbit p.Gal α) =
      rootSetEquivOrbit hp hα := (rfl)

/-! ## Orbits and monic irreducible factors -/

/-- Every monic irreducible factor of a nonzero `p` is the minimal polynomial of a root of `p`
in a splitting extension. -/
theorem exists_mem_rootSet_minpoly_eq (E : Type v) [CommRing E] [IsDomain E] [Algebra F E]
    [Fact ((p.map (algebraMap F E)).Splits)] (hp : p ≠ 0) (q : p.Factors) :
    ∃ x : p.rootSet E, minpoly F (x : E) = q := by
  have hsplits : ((q : F[X]).map (algebraMap F E)).Splits :=
    (Fact.out (p := ((p.map (algebraMap F E)).Splits))).of_dvd
      (by simpa using hp) (Polynomial.map_dvd _ q.dvd)
  obtain ⟨z, hz⟩ := hsplits.exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible q.irreducible).ne')
  have hzq : aeval z (q : F[X]) = 0 := by rwa [aeval_def, ← eval_map]
  refine ⟨⟨z, mem_rootSet.mpr ⟨hp, aeval_eq_zero_of_dvd_aeval_eq_zero q.dvd hzq⟩⟩, ?_⟩
  exact (minpoly.eq_of_irreducible_of_monic q.irreducible hzq q.monic).symm

variable (p) in
/-- The Galois orbits on the roots of a nonzero `p` in a splitting extension are in bijection
with its monic irreducible factors; the orbit of a root goes to its minimal polynomial. -/
noncomputable def orbitQuotientEquivFactors (hp : p ≠ 0) :
    MulAction.orbitRel.Quotient p.Gal (p.rootSet E) ≃ p.Factors :=
  Equiv.ofBijective
    (Quotient.lift
      (fun x : p.rootSet E =>
        (⟨minpoly F (x : E), by
          have hint : IsIntegral F (x : E) := (isAlgebraic_of_mem_rootSet x.property).isIntegral
          exact ⟨minpoly.irreducible hint, minpoly.monic hint,
            minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.property)⟩⟩ : p.Factors))
      fun _ _ hxy => Subtype.ext ((mem_orbit_iff_minpoly_eq E).mp hxy))
    ⟨by
      refine fun a b => Quotient.inductionOn₂ a b fun x y hxy => ?_
      exact Quotient.sound ((mem_orbit_iff_minpoly_eq E).mpr (Subtype.ext_iff.mp hxy)), by
      intro q
      obtain ⟨x, hx⟩ := exists_mem_rootSet_minpoly_eq E hp q
      exact ⟨Quotient.mk _ x, Subtype.ext hx⟩⟩

/-- The orbit-factor equivalence sends the orbit represented by `x` to `minpoly F x`. -/
@[simp]
theorem orbitQuotientEquivFactors_apply_mk (hp : p ≠ 0) (x : p.rootSet E) :
    ((orbitQuotientEquivFactors p E hp (Quotient.mk _ x) : p.Factors) : F[X])
      = minpoly F (x : E) :=
  (rfl)

/-- A factor corresponds to the orbit represented by `x` exactly when its underlying polynomial
is the minimal polynomial of `x`. -/
@[simp]
theorem orbitQuotientEquivFactors_symm_apply_eq_mk_iff (hp : p ≠ 0) (q : p.Factors)
    (x : p.rootSet E) :
    (orbitQuotientEquivFactors p E hp).symm q = Quotient.mk _ x ↔
      (q : F[X]) = minpoly F (x : E) := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, orbitQuotientEquivFactors_apply_mk]

/-- Along `TauCeti.orbitQuotientEquivFactors`, the degree of a separable monic irreducible factor
is the number of roots in the matching Galois orbit. -/
theorem natCard_orbit_eq_natDegree_factor (hp : p ≠ 0)
    (ω : MulAction.orbitRel.Quotient p.Gal (p.rootSet E))
    (hsep : ((orbitQuotientEquivFactors p E hp ω : p.Factors) : F[X]).Separable) :
    Nat.card (MulAction.orbitRel.Quotient.orbit ω)
      = ((orbitQuotientEquivFactors p E hp ω : p.Factors) : F[X]).natDegree := by
  induction ω using Quotient.inductionOn with
  | h x => exact natCard_orbit_eq_natDegree_minpoly E x (by simpa using hsep)

variable (p) in
/-- The number of Galois orbits on the roots of `p` is the number of its monic irreducible
factors. For `p = 0` both sides are `0`: there are no roots, and every monic irreducible
polynomial is a factor of `0`, of which there are infinitely many. -/
theorem natCard_orbitQuotient :
    Nat.card (MulAction.orbitRel.Quotient p.Gal (p.rootSet E))
      = Nat.card p.Factors := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [Nat.card_eq_zero_of_infinite (α := (0 : F[X]).Factors)]
    have : IsEmpty ((0 : F[X]).rootSet E) := by rw [rootSet_zero]; infer_instance
    rw [Nat.card_of_isEmpty]
  · exact Nat.card_congr (orbitQuotientEquivFactors p E hp)

/-! ## Transitivity without separability

Without separability, transitivity of the root action no longer forces irreducibility; what it
forces is that all roots have one minimal polynomial, so that `p` has a single monic irreducible
factor, repeated. The statements below make this exact, for an arbitrary splitting extension and
for the intrinsic action on the splitting field. -/

/-- For nonzero `p`, the Galois action on the roots in a splitting extension is transitive exactly
when `p` has at most one monic irreducible factor. -/
theorem isPretransitive_iff_subsingleton_factors (hp : p ≠ 0) :
    MulAction.IsPretransitive p.Gal (p.rootSet E) ↔ Subsingleton p.Factors := by
  rw [MulAction.pretransitive_iff_subsingleton_quotient]
  exact (orbitQuotientEquivFactors p E hp).subsingleton_congr

/-- **Transitivity without separability.** For nonzero `p`, the Galois action on the roots in a
splitting extension is transitive exactly when `p` is a unit times a power of one irreducible
polynomial.

A power higher than the first does occur: `(X ^ 2 - 2) ^ 2` over `ℚ` has a transitive root action
(`TauCeti.isPretransitive_gal_X_sq_sub_two_sq`). For separable `p` of positive degree only the
first power is possible, which is `TauCeti.isPretransitive_iff_irreducible`. -/
theorem isPretransitive_iff_exists_associated_pow (hp : p ≠ 0) :
    MulAction.IsPretransitive p.Gal (p.rootSet E) ↔
      ∃ q : F[X], Irreducible q ∧ ∃ n : ℕ, Associated (q ^ n) p :=
  (isPretransitive_iff_subsingleton_factors E hp).trans
    Factors.subsingleton_iff_exists_associated_pow

/-- For nonzero `p`, the intrinsic Galois action on the roots in the splitting field is transitive
exactly when `p` has at most one monic irreducible factor.

This is `TauCeti.isPretransitive_iff_subsingleton_factors` for the intrinsic action; see the note
on the action inside the splitting field for why that instance is not the one the general
statement carries. -/
theorem _root_.Polynomial.Gal.galActionAux_isPretransitive_iff_subsingleton_factors
    (hp : p ≠ 0) :
    MulAction.IsPretransitive p.Gal (p.rootSet p.SplittingField) ↔ Subsingleton p.Factors := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun h ↦ ?_⟩
  · -- Two factors are the minimal polynomials of two roots, which lie in one orbit.
    have : Fact ((p.map (algebraMap F p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
    obtain ⟨x, hx⟩ := exists_mem_rootSet_minpoly_eq p.SplittingField hp a
    obtain ⟨y, hy⟩ := exists_mem_rootSet_minpoly_eq p.SplittingField hp b
    obtain ⟨g, hg⟩ := h.exists_smul_eq y x
    exact Subtype.ext (hx.symm.trans
      ((mem_orbit_iff_minpoly_eq_splittingField.mp ⟨g, hg⟩).trans hy))
  · obtain ⟨q, hq, n, hqp⟩ := Factors.subsingleton_iff_exists_associated_pow.mp h
    exact Gal.galActionAux_isPretransitive_of_dvd_pow hq hqp.symm.dvd

/-- **Transitivity without separability, inside the splitting field.** For nonzero `p`, the
intrinsic Galois action on the roots in the splitting field is transitive exactly when `p` is a
unit times a power of one irreducible polynomial.

This is `TauCeti.isPretransitive_iff_exists_associated_pow` for the intrinsic action. -/
theorem _root_.Polynomial.Gal.galActionAux_isPretransitive_iff_exists_associated_pow
    (hp : p ≠ 0) :
    MulAction.IsPretransitive p.Gal (p.rootSet p.SplittingField) ↔
      ∃ q : F[X], Irreducible q ∧ ∃ n : ℕ, Associated (q ^ n) p :=
  (Gal.galActionAux_isPretransitive_iff_subsingleton_factors hp).trans
    Factors.subsingleton_iff_exists_associated_pow

end TauCeti
