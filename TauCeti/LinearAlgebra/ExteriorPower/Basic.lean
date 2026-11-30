/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.Data.Fin.StrictMono
import TauCeti.Algebra.BigOperators.Ring.SquareZero
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Further results on exterior powers

This file records that the `d`th exterior power of a finite free module over a commutative ring
vanishes as soon as `d` exceeds the rank of the module, and that exterior powers of projective
modules are projective.

It then builds the surjection `exteriorPower.fromTensorPower : ⨂[R]^n M →ₗ[R] ⋀[R]^n M` that is
left inverse, up to the factor `n!`, to Mathlib's antisymmetrization
`exteriorPower.toTensorPower`: composing the antisymmetrization with it is `n! • id` on the exterior
power, while composing the two the other way round is the antisymmetrization operator
`∑_σ sgn(σ) σ` on the tensor power. Consequently the antisymmetrization is injective once
multiplication by `n!` is injective on the exterior power, for instance when `n!` is a unit in the
base ring, and its image is the image of that operator. That is the statement a Young
symmetrizer of a one-column shape consumes.

Finally, it describes images of exterior powers under induced maps: inside the exterior algebra,
the image of `⋀ⁿ M` under `f` is the `n`th power of the degree-one image of `f`, and over a field an
injective map embeds `⋀ⁿ V` with its binomial dimension, with no finiteness assumption since a
positive exterior power of an infinite-dimensional space is infinite-dimensional. Over a domain,
when the exterior power is torsion-free (for instance over a field), an exterior product with more
factors in a finitely generated submodule than its rank vanishes, and moving the remaining factors
by vectors of that submodule does not change the product. It also packages the `r`-th exterior power
`exteriorPower.pow x r : ⋀[R]^(k * r) M` of a `k`-vector `x`, together with the multinomial /
Pfaffian power formulas for sums of weighted decomposable two-vectors.

## Main definitions

* `exteriorPower.fromTensorPower` is the canonical surjection of the tensor power onto the
  exterior power.
* `LinearEquiv.exteriorPower` is the equivalence of exterior powers induced by a linear
  equivalence.
* `exteriorPower.pow`: the `r`-th exterior power `x ^ r ∈ ⋀[R]^(k * r) M` of `x ∈ ⋀[R]^k M`,
  commuting with induced maps (`exteriorPower.map_pow`).

## Main results

* `exteriorPower.mem_span_ιMulti`: every element of `⋀[R]^n M` is in the span of the
  decomposable vectors.
* `exteriorPower.coe_ιMulti_two`: in the exterior algebra, `m ∧ a` is the product `ι m * ι a`.
* `exteriorPower.eq_zero_of_finrank_lt` states that every element of `⋀[R]^d M` is zero when
  `Module.finrank R M < d`.
* `exteriorPower.instProjective`: exterior powers of projective modules are projective.
* `exteriorPower.fromTensorPower_comp_toTensorPower`: antisymmetrizing and projecting back is
  multiplication by `n!`, whence `exteriorPower.toTensorPower_injective`.
* `exteriorPower.ιMulti_family_eq_ιMulti`: the term of `exteriorPower.ιMulti_family R n v` at
  the only `n`-element subset of `Fin n` is the exterior product of `v`.
* `exteriorPower.ιMulti_ne_zero_iff`: over a field, an exterior product of vectors is nonzero
  exactly when the vectors are linearly independent.
* `exteriorPower.ιMulti_comp_ne_zero_of_eq_basis`: lifts along a linear map `g` of a basis of its
  target have a nonzero exterior product.
* `exteriorPower.ιMulti_append_subtype_ne_zero`: linearly independent families in two disjoint
  subspaces have a nonzero joint exterior product.
* `exteriorPower.toTensorPower_injective_of_projective`: antisymmetrization is injective for
  projective modules in every characteristic, without factorial invertibility.
* `exteriorPower.range_toTensorPower`: the image of the antisymmetrization is the image of the
  antisymmetrization operator on the tensor power.
* `exteriorPower.map_apply_ιMulti_two`, `exteriorPower.map_apply_map_of_comp_eq` and
  `exteriorPower.map_bijective`: the map induced by `f` sends a two-vector `u ∧ w` to
  `f u ∧ f w`, induced maps preserve commuting squares, and bijective maps induce bijections of
  exterior powers.
* `exteriorPower.exists_finite_mem_range_map`: every element of an exterior power comes from
  the exterior power of a finitely generated submodule.
* `exteriorPower.map_smul_eq_pow_smul`: the map induced by `c • f` on the `n`th exterior power is
  `c ^ n` times the map induced by `f`.
* `exteriorPower.ofEq_ιMulti`: the identification of exterior powers of equal degree renumbers the
  factors of an exterior product.
* `Submodule.ιMulti_eq_zero_of_finrank_lt`: in a torsion-free exterior power over a domain, an
  exterior product vanishes when more of its factors than the rank of a finitely generated
  submodule lie in that submodule.
* `Submodule.ιMulti_eq_of_sub_mem`: in a torsion-free exterior power over a domain, an exterior
  product with at least `rank P` factors in a finitely generated submodule `P` is unchanged when
  its other factors are moved by vectors of `P`.
* `exteriorPower.toTensorPower_comp_map` and `exteriorPower.map_comp_fromTensorPower`: the
  antisymmetrization and the canonical surjection are natural in the module.
* `TauCeti.ExteriorAlgebra.ιMulti_comp_cast`: an exterior product in the exterior algebra is
  unchanged by renumbering its factors along `Fin.cast`, an empty part of an appended family can
  be dropped (`TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_left`,
  `TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right`), and
  `TauCeti.ExteriorAlgebra.ιMulti_comp_append` splits the image of an appended family;
  `TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast` multiplies two renumbered families.
* `TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero`: an exterior product of a family indexed by `Fin n`
  with `n = 0` is `1`.
* `TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul`: exterior products of `i` and
  `j` vectors commute up to the scalar sign `(-1) ^ (j * i)`, and so do all elements of `⋀ⁱ M`
  and `⋀ʲ M` (`TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem`), also in front of a
  further factor (`ExteriorAlgebra.ιMulti_mul_ιMulti_mul_eq_neg_one_pow_smul`); elements of
  even degree are central (`TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even`).
* `TauCeti.ExteriorAlgebra.smul_ιMulti_two_mul_self`,
  `TauCeti.ExteriorAlgebra.prod_map_finRange_smul_ιMulti_two`,
  `TauCeti.ExteriorAlgebra.noncommProd_univ_smul_ιMulti_two`,
  `TauCeti.ExteriorAlgebra.noncommProd_powersetCard_smul_ιMulti_two`,
  `TauCeti.ExteriorAlgebra.pow_sum_smul_ιMulti_two_powersetCard`, and
  `TauCeti.ExteriorAlgebra.pow_sum_smul_ιMulti_two`: products and `r`-th powers of weighted
  decomposable two-vectors in the exterior algebra.
* `exteriorPower.pow_sum_smul_ιMulti_two_powersetCard`,
  `exteriorPower.inv_factorial_smul_pow_sum_smul_ιMulti_two_powersetCard`,
  `exteriorPower.pow_sum_smul_ιMulti_two`, and
  `exteriorPower.inv_factorial_smul_pow_sum_smul_ιMulti_two`: exterior-power and divided-power
  forms of the weighted two-vector identity.
* `TauCeti.ExteriorAlgebra.exteriorPower_map_map`: the image of `⋀ⁿ M` in the exterior algebra
  under the map induced by `f` is the `n`th power of the degree-one image of `f`; in particular
  that map preserves the exterior degree (`LinearMap.exteriorAlgebra_map_mem_exteriorPower`).
* `TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one` and
  `TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one`: the first exterior power consists of
  the vectors, and `ExteriorAlgebra.ιInv` recovers the vector from its image.
* `TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower` and `TauCeti.ExteriorAlgebra.wedgeLeft`:
  left multiplication by a vector carries `⋀ⁿ M` into `⋀ⁿ⁺¹ M`, packaged as the linear map
  `v ↦ m ∧ v` with values in degree `n + 1`; it squares to zero
  (`TauCeti.ExteriorAlgebra.wedgeLeft_comp_wedgeLeft`), and
  `TauCeti.ExteriorAlgebra.wedgeLeftₗ` is exterior multiplication as a bilinear map.
* `ExteriorAlgebra.ι_mul_ιMulti`: prepending a vector to a pure wedge in `ExteriorAlgebra R M`.
* `ExteriorAlgebra.basis_mem_exteriorPower`: every wedge-basis element `b.ExteriorAlgebra S`
  lies in `⋀[R]^S.card M`.
* `TauCeti.ExteriorAlgebra.linearMap_ext_exteriorPower` and
  `TauCeti.ExteriorAlgebra.linearMap_ext₂_exteriorPower`: semilinear and sesquilinear maps out of
  `ExteriorAlgebra R M` are determined on homogeneous exterior powers.
* `exteriorPower.not_finite_of_not_finite`: a positive exterior power of an infinite-dimensional
  vector space is infinite-dimensional.
* `TauCeti.exteriorPower.finrank_range_map`: over a field, the image of `⋀ⁿ V` under the map
  induced by an injective linear map has dimension `(dim V).choose n`.
* `TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero`: over a field, a vector lies in
  the span of a linearly independent family exactly when its product with the exterior product of
  the family vanishes.
* `TauCeti.exteriorPower.span_singleton_ιMulti_eq_top_of_span_eq_top`: the wedge of a spanning
  family of `n` vectors spans `⋀ⁿ M`; over a field, `n` vectors of an `n`-dimensional space span
  it exactly when their wedge spans its top exterior power
  (`TauCeti.exteriorPower.span_singleton_ιMulti_eq_top_iff`).

* `LinearEquiv.coe_exteriorPower_apply`: the exterior-algebra action of an induced equivalence.
* `exteriorPower.coe_eq_algebraMap_zeroEquiv`: the scalar empty-product coordinate in degree zero.

## References

The results use Mathlib's exterior-power basis and dimension formula from
`Mathlib.LinearAlgebra.ExteriorPower.Basis`, by Sophie Morel and Daniel Morrison.
-/

public section

open scoped BigOperators TensorProduct

universe u w

variable {R : Type u} {M : Type w}

namespace exteriorPower

/-- Every element of `⋀[R]^n M` lies in the span of the decomposable vectors; this is the
membership form of `exteriorPower.ιMulti_span`, ready for `Submodule.span_induction`. -/
theorem mem_span_ιMulti [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (x : ⋀[R]^n M) :
    x ∈ Submodule.span R (Set.range (ιMulti R n)) :=
  ιMulti_span R n M ▸ Submodule.mem_top

/-- In the exterior algebra, the exterior product of two vectors is the product of their images:
`m ∧ a = ι m * ι a`. -/
theorem coe_ιMulti_two [CommRing R] [AddCommGroup M] [Module R M] (m a : M) :
    (ιMulti R 2 ![m, a] : _root_.ExteriorAlgebra R M) =
      _root_.ExteriorAlgebra.ι R m * _root_.ExteriorAlgebra.ι R a := by
  simp [_root_.ExteriorAlgebra.ιMulti_apply]

section Vanishing

variable [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]

/-- An exterior power above the rank of a finite free module is zero. -/
theorem eq_zero_of_finrank_lt (d : ℕ) (h : Module.finrank R M < d) (x : ⋀[R]^d M) :
    x = 0 := by
  have : Subsingleton (⋀[R]^d M) := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Module.subsingleton R _
    · exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Module.finBasis R M)
        (Module.finBasis R M).span_eq d (by simpa using h)
  exact Subsingleton.elim x 0

end Vanishing

/-! ### Projectivity -/

section Projective

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- Exterior powers of a projective module are projective: `⋀[R]^n M` is a direct summand of the
exterior power of the free module `M →₀ R`. -/
instance instProjective [Module.Projective R M] (n : ℕ) : Module.Projective R (⋀[R]^n M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  refine .of_split (map n s) (map n (Finsupp.linearCombination R id)) ?_
  rw [← map_comp, hs, map_id]

end Projective

/-! ### The exterior power as a quotient of the tensor power -/

section FromTensorPower

variable [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)

variable (R M) in
/-- **The canonical surjection of the tensor power onto the exterior power**, sending a pure
tensor to the corresponding exterior product.

Mathlib's `exteriorPower.toTensorPower` runs the other way, by antisymmetrization; antisymmetrizing
and then projecting back is `n!` on the exterior power, while projecting and then antisymmetrizing
is the antisymmetrization operator `∑_σ sgn(σ) σ` on the tensor power. -/
noncomputable def fromTensorPower : (⨂[R]^n M) →ₗ[R] ⋀[R]^n M :=
  PiTensorProduct.lift (ιMulti R n).toMultilinearMap

@[simp]
theorem fromTensorPower_tprod (m : Fin n → M) :
    fromTensorPower R M n (PiTensorProduct.tprod R m) = ιMulti R n m :=
  PiTensorProduct.lift.tprod m

theorem fromTensorPower_surjective : Function.Surjective (fromTensorPower R M n) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← ιMulti_span R n M, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact ⟨PiTensorProduct.tprod R v, fromTensorPower_tprod n v⟩

/-- Antisymmetrizing an exterior product and projecting it back multiplies by `n!`: each of the
`n!` signed reorderings returns the same exterior product. -/
@[simp]
theorem fromTensorPower_comp_toTensorPower :
    (fromTensorPower R M n) ∘ₗ (toTensorPower R M n) =
      n.factorial • LinearMap.id (R := R) (M := ⋀[R]^n M) := by
  refine LinearMap.ext_on (ιMulti_span R n M) ?_
  rintro _ ⟨v, rfl⟩
  have hsq : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ)) * ((Equiv.Perm.sign σ : ℤ)) = 1 := fun σ => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ)) • ιMulti R n (fun i => v (σ i)) = ιMulti R n v := fun σ => by
    rw [← Function.comp_def v σ, (ιMulti R n).map_perm, Units.smul_def, smul_smul, hsq, one_smul]
  rw [LinearMap.coe_comp, Function.comp_apply, toTensorPower_apply_ιMulti, map_sum]
  simp only [Units.smul_def, map_zsmul, fromTensorPower_tprod, h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The antisymmetrization is injective as soon as multiplication by `n!` is injective on the
exterior power, for instance when `n!` is a unit in the base ring, as over a `ℚ`-algebra (see
`IsUnit.isSMulRegular`). -/
theorem toTensorPower_injective (h : IsSMulRegular (⋀[R]^n M) (n.factorial : R)) :
    Function.Injective (toTensorPower R M n) := fun x y hxy => h <| by
  -- Projecting back with the canonical surjection multiplies by `n!`.
  have hxy' : ((fromTensorPower R M n) ∘ₗ toTensorPower R M n) x =
      ((fromTensorPower R M n) ∘ₗ toTensorPower R M n) y :=
    congrArg (fromTensorPower R M n) hxy
  simpa [Nat.cast_smul_eq_nsmul] using hxy'

/-- Projecting a tensor to the exterior power and antisymmetrizing it back is the
antisymmetrization operator `∑_σ sgn(σ) σ` of the tensor power. -/
theorem toTensorPower_comp_fromTensorPower :
    (toTensorPower R M n) ∘ₗ (fromTensorPower R M n) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        (PiTensorProduct.reindex R (fun _ : Fin n => M) σ).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.coe_comp, Function.comp_apply, fromTensorPower_tprod,
    toTensorPower_apply_ιMulti, LinearMap.sum_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  simp [Units.smul_def, Equiv.Perm.inv_def]

/-- The antisymmetrization is natural in the module. -/
theorem toTensorPower_comp_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (toTensorPower R N n) ∘ₗ (map n f) =
      (PiTensorProduct.map fun _ : Fin n => f) ∘ₗ (toTensorPower R M n) := by
  refine LinearMap.ext_on (ιMulti_span R n M) ?_
  rintro _ ⟨v, rfl⟩
  simp [Units.smul_def, Function.comp_def]

/-- The canonical surjection is natural in the module. -/
theorem map_comp_fromTensorPower {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (map n f) ∘ₗ (fromTensorPower R M n) =
      (fromTensorPower R N n) ∘ₗ (PiTensorProduct.map fun _ : Fin n => f) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  simp [Function.comp_def]

/-- The image of the antisymmetrization is the image of the antisymmetrization operator
`∑_σ sgn(σ) σ` on the tensor power. -/
theorem range_toTensorPower :
    LinearMap.range (toTensorPower R M n) =
      LinearMap.range (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        (PiTensorProduct.reindex R (fun _ : Fin n => M) σ).toLinearMap) := by
  rw [← toTensorPower_comp_fromTensorPower, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (fromTensorPower_surjective n), Submodule.map_top]

end FromTensorPower

/-! ### Antisymmetrization of projective modules -/

section Antisymmetrization

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- Pairing with a pure exterior product of linear forms factors through the
antisymmetrization into the tensor power. -/
theorem pairingDual_ιMulti_apply {n : ℕ} (g : Fin n → Module.Dual R M) (x : ⋀[R]^n M) :
    pairingDual R M n (ιMulti R n g) x =
      TensorPower.multilinearMapToDual R M n g (toTensorPower R M n x) := by
  simp [pairingDual, alternatingMapToDual]

/-- Antisymmetrization embeds every exterior power of a projective module into its tensor power,
over any commutative ring, without requiring the factorial to be invertible. -/
theorem toTensorPower_injective_of_projective [Module.Projective R M] {n : ℕ} :
    Function.Injective (toTensorPower R M n) := by
  classical
  -- For the free module `M →₀ R`, each exterior-basis coordinate factors through
  -- antisymmetrization.
  have hfree : Function.Injective (toTensorPower R (M →₀ R) n) := by
    let : LinearOrder M := linearOrderOfSTO WellOrderingRel
    intro x y h
    apply ((Finsupp.basisSingleOne (R := R) (ι := M)).exteriorPower n).repr.injective
    ext s
    rw [basis_repr_apply, basis_repr_apply]
    simp only [ιMultiDual, ιMulti_family, pairingDual_ιMulti_apply, h]
  -- `M` is a retract of `M →₀ R`, and antisymmetrization is natural.
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  have hnat := LinearMap.congr_fun (toTensorPower_comp_map n s)
  simp only [LinearMap.comp_apply] at hnat
  exact fun x y h ↦ map_injective (n := n) _ hs (hfree (by rw [hnat, hnat, h]))

end Antisymmetrization

/-! ### Exterior products of `n` vectors in degree `n` -/

section Family

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- In the basis-style family `ιMulti_family R n v` of exterior products of subfamilies of
`v : Fin n → M`, the term at the only `n`-element subset of `Fin n` is the exterior product of
`v`. -/
theorem ιMulti_family_eq_ιMulti {n : ℕ} (v : Fin n → M) (s : Set.powersetCard (Fin n) n) :
    ιMulti_family R n v s = ιMulti R n v := by
  -- The only `n`-element subset of `Fin n` is enumerated by the identity.
  have hs : (s : Finset (Fin n)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [s.prop, Fintype.card_fin])
  have he : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = id := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (Finset.orderEmbOfFin_unique s.prop (fun _ ↦ hs ▸ Finset.mem_univ _)
      strictMono_id).symm
  simp [ιMulti_family, he]

end Family

/-! ### Exterior products over a field -/

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Over a field, the exterior product of `n` vectors is nonzero exactly when they are linearly
independent. -/
theorem ιMulti_ne_zero_iff {n : ℕ} (v : Fin n → V) :
    ιMulti K n v ≠ 0 ↔ LinearIndependent K v := by
  refine ⟨fun h ↦ by_contra fun hv ↦ h ((ιMulti K n).map_linearDependent v hv), fun hv ↦ ?_⟩
  have hs : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [← ιMulti_family_eq_ιMulti v (Set.powersetCard.ofCard hs)]
  exact (ιMulti_family_linearIndependent_field (n := n) hv).ne_zero _

/-- The exterior product of lifts `v₁, …, vₙ` along `g` of the vectors of a basis of `W` is
nonzero. -/
theorem ιMulti_comp_ne_zero_of_eq_basis {W : Type*} [AddCommGroup W] [Module K W]
    {g : V →ₗ[K] W} {n : ℕ} {b : Module.Basis (Fin n) K W} {v : Fin n → V}
    (hv : ∀ i, g (v i) = b i) : ιMulti K n (g ∘ v) ≠ 0 := by
  rw [show g ∘ v = ⇑b from funext hv]
  exact (ιMulti_ne_zero_iff _).2 b.linearIndependent

/-- A family of vectors of `p` followed by a family of vectors of `q` has a nonzero exterior
product when both families are linearly independent and `p`, `q` are disjoint. -/
theorem ιMulti_append_subtype_ne_zero {p q : Submodule K V} (hpq : Disjoint p q) {m n : ℕ}
    {a : Fin m → p} {b : Fin n → q} (ha : LinearIndependent K a) (hb : LinearIndependent K b) :
    ιMulti K (m + n) (Fin.append (p.subtype ∘ a) (q.subtype ∘ b)) ≠ 0 := by
  rw [ιMulti_ne_zero_iff]
  refine TauCeti.linearIndependent_fin_append.2
    ⟨ha.map' _ p.ker_subtype, hb.map' _ q.ker_subtype, hpq.mono ?_ ?_⟩
  · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (a i).property)
  · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i).property)

end Field

/-! ### Induced maps -/

section Bijective

variable [CommRing R] [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

/-- Mapping a decomposable two-vector `u ∧ w` by `exteriorPower.map 2 f` gives `f u ∧ f w`. -/
theorem map_apply_ιMulti_two (f : M →ₗ[R] N) (u w : M) :
    map 2 f (ιMulti R 2 ![u, w]) = ιMulti R 2 ![f u, f w] := by
  rw [map_apply_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exterior powers carry a commuting square `e' ∘ f = g ∘ e` of linear maps to a commuting
square. -/
theorem map_apply_map_of_comp_eq {n : ℕ} {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {e : M →ₗ[R] N}
    {e' : M' →ₗ[R] N'} (h : e' ∘ₗ f = g ∘ₗ e) (y : ⋀[R]^n M) :
    map n e' (map n f y) = map n g (map n e y) := by
  rw [← LinearMap.comp_apply (map n e'), ← map_comp, h, map_comp, LinearMap.comp_apply]

/-- A bijective linear map induces a bijective map on every exterior power. -/
theorem map_bijective {n : ℕ} {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    Function.Bijective (map n f) :=
  ⟨map_injective (LinearEquiv.ofBijective f hf).symm.toLinearMap (by ext; simp),
    map_surjective hf.2⟩

/-- Every element of `⋀ⁿ M` lies in the image of `⋀ⁿ W → ⋀ⁿ M` for some finitely generated
submodule `W ≤ M`. -/
theorem exists_finite_mem_range_map {n : ℕ} (X : ⋀[R]^n M) :
    ∃ W : Submodule R M, Module.Finite R W ∧ X ∈ LinearMap.range (map n W.subtype) := by
  induction mem_span_ιMulti X using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine ⟨Submodule.span R (Set.range v), Module.Finite.span_of_finite R (Set.finite_range v),
      ιMulti R n fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩, ?_⟩
    simp [map_apply_ιMulti, Function.comp_def]
  | zero => exact ⟨⊥, inferInstance, 0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨W₁, _, x₁, rfl⟩ := hx
    obtain ⟨W₂, _, y₂, rfl⟩ := hy
    refine ⟨W₁ ⊔ W₂, inferInstance,
      map n (Submodule.inclusion le_sup_left) x₁ + map n (Submodule.inclusion le_sup_right) y₂, ?_⟩
    simp [← LinearMap.comp_apply, ← map_comp, Submodule.subtype_comp_inclusion]
  | smul r x _ hx =>
    obtain ⟨W, hW, x₀, rfl⟩ := hx
    exact ⟨W, hW, r • x₀, map_smul _ _ _⟩

/-- Scaling a linear map by `c` scales the induced map on the `n`th exterior power by `c ^ n`. -/
@[simp] theorem map_smul_eq_pow_smul (n : ℕ) (c : R) (f : M →ₗ[R] N) :
    map n (c • f) = c ^ n • map n f := by
  apply linearMap_ext
  ext m
  have hm : ⇑(c • f) ∘ m = fun i ↦ c • (f ∘ m) i := funext fun _ ↦ rfl
  simp only [LinearMap.compAlternatingMap_apply, map_apply_ιMulti, LinearMap.smul_apply, hm,
    AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Bijective

/-! ### Exterior powers of equal degree -/

section OfEq

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- Exterior powers of equal degree are equal, and the identification renumbers the factors of an
exterior product. -/
theorem ofEq_ιMulti {n m : ℕ} (h : n = m) (v : Fin n → M) :
    LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) h) (ιMulti R n v) =
      ιMulti R m (v ∘ Fin.cast h.symm) := by
  subst h
  rfl

end OfEq

/-- A degree-zero exterior vector is the scalar empty product in the exterior algebra. -/
theorem coe_eq_algebraMap_zeroEquiv {K : Type*} [CommRing K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (a : ⋀[K]^0 V) :
    (a : ExteriorAlgebra K V) =
      algebraMap K (ExteriorAlgebra K V) (exteriorPower.zeroEquiv K V a) := by
  obtain ⟨r, rfl⟩ := (exteriorPower.zeroEquiv K V).symm.surjective a
  simp only [exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul_of_tower,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply,
    map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one,
    Algebra.algebraMap_eq_smul_one]

end exteriorPower

/-! ### Exterior powers of linear equivalences -/

namespace LinearEquiv

variable [CommRing R] [AddCommGroup M] [Module R M] {N P : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- A linear equivalence `e : M ≃ N` induces an equivalence `⋀ⁿ M ≃ ⋀ⁿ N` of every exterior
power, sending `m₁ ∧ ⋯ ∧ mₙ` to `e m₁ ∧ ⋯ ∧ e mₙ` (`LinearEquiv.exteriorPower_apply_ιMulti`). The
inverse is the map induced by `e.symm`, so `LinearEquiv.exteriorPower_symm` holds by definition. -/
@[expose] noncomputable def exteriorPower (e : M ≃ₗ[R] N) (n : ℕ) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  .ofLinearMap (_root_.exteriorPower.map n e.toLinearMap)
    (_root_.exteriorPower.map n e.symm.toLinearMap)
    (by rw [← _root_.exteriorPower.map_comp]; simp)
    (by rw [← _root_.exteriorPower.map_comp]; simp)

/-- The underlying linear map is the map induced on exterior powers. -/
@[simp]
theorem exteriorPower_toLinearMap (e : M ≃ₗ[R] N) (n : ℕ) :
    (e.exteriorPower n).toLinearMap = _root_.exteriorPower.map n e.toLinearMap :=
  (rfl)

@[simp]
theorem exteriorPower_apply_ιMulti (e : M ≃ₗ[R] N) (n : ℕ) (m : Fin n → M) :
    e.exteriorPower n (_root_.exteriorPower.ιMulti R n m) =
      _root_.exteriorPower.ιMulti R n (e ∘ m) :=
  _root_.exteriorPower.map_apply_ιMulti e.toLinearMap m

@[simp]
theorem exteriorPower_symm (e : M ≃ₗ[R] N) (n : ℕ) :
    (e.exteriorPower n).symm = e.symm.exteriorPower n :=
  (rfl)

/-- The map induced by a linear equivalence `e` inverts the map induced by `e.symm`: the inverse
law of `LinearEquiv.exteriorPower`, stated for the underlying maps. -/
@[simp]
theorem _root_.exteriorPower.map_map_symm {n : ℕ} (e : M ≃ₗ[R] N) (x : ⋀[R]^n N) :
    _root_.exteriorPower.map n e.toLinearMap (_root_.exteriorPower.map n e.symm.toLinearMap x) =
      x :=
  (e.exteriorPower n).apply_symm_apply x

/-- The map induced by `e.symm` inverts the map induced by a linear equivalence `e`: the inverse
law of `LinearEquiv.exteriorPower`, stated for the underlying maps. -/
@[simp]
theorem _root_.exteriorPower.map_symm_map {n : ℕ} (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) :
    _root_.exteriorPower.map n e.symm.toLinearMap (_root_.exteriorPower.map n e.toLinearMap x) =
      x :=
  (e.exteriorPower n).symm_apply_apply x

@[simp]
theorem exteriorPower_refl (n : ℕ) :
    (LinearEquiv.refl R M).exteriorPower n = LinearEquiv.refl R _ :=
  toLinearMap_injective <| by simp

@[simp]
theorem exteriorPower_trans (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P) (n : ℕ) :
    (e.trans e').exteriorPower n = (e.exteriorPower n).trans (e'.exteriorPower n) :=
  toLinearMap_injective <| by
    simp only [coe_trans, exteriorPower_toLinearMap, _root_.exteriorPower.map_comp]

/-- The induced equivalence of exterior powers acts by the exterior-algebra map. -/
@[simp]
theorem coe_exteriorPower_apply {R : Type u} [CommRing R]
    {U : Type w₁} [AddCommGroup U] [Module R U]
    {V : Type w₂} [AddCommGroup V] [Module R V]
    (e : U ≃ₗ[R] V) (n : ℕ) (a : ⋀[R]^n U) :
    (e.exteriorPower n a : ExteriorAlgebra R V) = ExteriorAlgebra.map e.toLinearMap a := by
  have h : e.exteriorPower n a = exteriorPower.map n e.toLinearMap a := by
    simpa only [LinearEquiv.coe_coe] using
      LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap e n) a
  exact (congrArg (fun v : ⋀[R]^n V ↦ (v : ExteriorAlgebra R V)) h).trans
    (exteriorPower.coe_map _ _)

end LinearEquiv



/-! ### Exterior products with factors in a submodule -/

namespace Submodule

variable [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- An exterior product vanishes as soon as more of its factors than the rank of a finitely
generated submodule lie in that submodule, provided the exterior power is torsion-free, as it is
over a field or for a free module over a domain. -/
theorem ιMulti_eq_zero_of_finrank_lt {n : ℕ} [Module.IsTorsionFree R (⋀[R]^n M)]
    {x : Fin n → M} (P : Submodule R M) [Module.Finite R P] (s : Finset (Fin n))
    (hs : Module.finrank R P < s.card) (hx : ∀ i ∈ s, x i ∈ P) :
    exteriorPower.ιMulti R n x = 0 := by
  refine (exteriorPower.ιMulti R n).map_linearDependent x fun hli ↦ hs.not_ge ?_
  have hli' : LinearIndependent R (fun i : s ↦ (⟨x i, hx i i.property⟩ : P)) :=
    LinearIndependent.of_comp P.subtype (hli.comp _ Subtype.val_injective)
  simpa using hli'.fintype_card_le_finrank

/-- Let `P` be a finitely generated submodule and `s` a set of at least `rank P` indices at which
the factors of an exterior product lie in `P`, where the exterior power is torsion-free. Then
moving the factors at the other indices by vectors of `P` does not change the product. -/
theorem ιMulti_eq_of_sub_mem {n : ℕ} [Module.IsTorsionFree R (⋀[R]^n M)] {x x' : Fin n → M}
    (P : Submodule R M) [Module.Finite R P] (s : Finset (Fin n))
    (hs : Module.finrank R P ≤ s.card) (hx : ∀ i ∈ s, x i ∈ P) (heq : ∀ i ∈ s, x' i = x i)
    (hsub : ∀ i ∉ s, x i - x' i ∈ P) :
    exteriorPower.ιMulti R n x = exteriorPower.ιMulti R n x' := by
  classical
  -- Replace the factors of `x` by those of `x'` one index at a time.
  suffices ∀ t : Finset (Fin n),
      exteriorPower.ιMulti R n (t.piecewise x' x) = exteriorPower.ιMulti R n x by
    simpa using (this Finset.univ).symm
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    set y := t.piecewise x' x
    have hyj : y j = x j := Finset.piecewise_eq_of_notMem _ _ _ hj
    rw [Finset.piecewise_insert, ← ih]
    by_cases hjs : j ∈ s
    · rw [heq j hjs, ← hyj, Function.update_eq_self]
    -- The factors at `s` and the factor `x j - x' j` at `j` are `card s + 1` vectors of `P`.
    have hzero : exteriorPower.ιMulti R n (Function.update y j (x j - x' j)) = 0 := by
      refine P.ιMulti_eq_zero_of_finrank_lt (insert j s) ?_ fun i hi ↦ ?_
      · rw [Finset.card_insert_of_notMem hjs]
        omega
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hsub i hjs
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hjs)]
          by_cases hit : i ∈ t <;> simp [y, hit, heq i hi, hx i hi]
    rw [AlternatingMap.map_update_sub, sub_eq_zero, ← hyj, Function.update_eq_self] at hzero
    exact hzero.symm

end Submodule

namespace TauCeti

namespace ExteriorAlgebra

variable [CommRing R] [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

/-- An exterior product in the exterior algebra is unchanged by renumbering its factors along
`Fin.cast`. -/
@[simp]
theorem ιMulti_comp_cast {n m : ℕ} (h : n = m) (v : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R n (v ∘ Fin.cast h) = _root_.ExteriorAlgebra.ιMulti R m v := by
  subst h
  rfl

/-- An exterior product with a number of factors equal to zero, but not definitionally `0`, is the
empty product `1`. -/
theorem ιMulti_of_eq_zero {n : ℕ} (h : n = 0) (v : Fin n → M) :
    _root_.ExteriorAlgebra.ιMulti R n v = 1 := by
  subst h
  exact _root_.ExteriorAlgebra.ιMulti_zero_apply v

/-- The exterior product of an appended family whose first part is empty is the exterior product
of the second part. -/
theorem ιMulti_append_of_eq_zero_left {n m : ℕ} (hn : n = 0) (a : Fin n → M) (b : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R (n + m) (Fin.append a b) =
      _root_.ExteriorAlgebra.ιMulti R m b := by
  rw [← _root_.ExteriorAlgebra.ιMulti_mul_ιMulti, ιMulti_of_eq_zero hn, one_mul]

/-- The exterior product of an appended family whose second part is empty is the exterior product
of the first part. -/
theorem ιMulti_append_of_eq_zero_right {n m : ℕ} (hm : m = 0) (a : Fin n → M) (b : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R (n + m) (Fin.append a b) =
      _root_.ExteriorAlgebra.ιMulti R n a := by
  rw [← _root_.ExteriorAlgebra.ιMulti_mul_ιMulti, ιMulti_of_eq_zero hm, mul_one]

/-- The exterior product of the image of an appended family under a linear map splits as the
product of the exterior products of the images of the two parts. -/
theorem ιMulti_comp_append {n m : ℕ} (f : M →ₗ[R] N) (a : Fin n → M) (b : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R (n + m) (f ∘ Fin.append a b) =
      _root_.ExteriorAlgebra.ιMulti R n (f ∘ a) * _root_.ExteriorAlgebra.ιMulti R m (f ∘ b) := by
  rw [← _root_.ExteriorAlgebra.map_apply_ιMulti, ← _root_.ExteriorAlgebra.ιMulti_mul_ιMulti,
    map_mul, _root_.ExteriorAlgebra.map_apply_ιMulti, _root_.ExteriorAlgebra.map_apply_ιMulti]

/-- Exterior products of two families renumbered along `Fin.cast` multiply to the exterior
product of their concatenation. -/
theorem ιMulti_append_comp_cast {n₁ n₂ m₁ m₂ : ℕ} (x : Fin m₁ → M) (y : Fin m₂ → M)
    (h₁ : n₁ = m₁) (h₂ : n₂ = m₂) :
    _root_.ExteriorAlgebra.ιMulti R (n₁ + n₂) (Fin.append (x ∘ Fin.cast h₁) (y ∘ Fin.cast h₂)) =
      _root_.ExteriorAlgebra.ιMulti R m₁ x * _root_.ExteriorAlgebra.ιMulti R m₂ y := by
  rw [← ιMulti_comp_cast h₁ x, ← ιMulti_comp_cast h₂ y, _root_.ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- Exterior products of `i` and `j` vectors commute up to the sign `(-1) ^ (j * i)`, written
with a scalar of the base ring rather than Mathlib's unit of `ℤ`
(`ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm`). -/
theorem ιMulti_mul_ιMulti_eq_neg_one_pow_smul {i j : ℕ} (u : Fin i → M) (v : Fin j → M) :
    _root_.ExteriorAlgebra.ιMulti R i u * _root_.ExteriorAlgebra.ιMulti R j v =
      (-1 : R) ^ (j * i) •
        (_root_.ExteriorAlgebra.ιMulti R j v * _root_.ExteriorAlgebra.ιMulti R i u) := by
  rw [_root_.ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R]
  norm_num

/-- Exterior products of `i` and `j` vectors commute up to the sign `(-1) ^ (j * i)` also in front
of a further factor `x`: `u ∧ (v ∧ x) = (-1) ^ (j * i) • (v ∧ (u ∧ x))`. -/
theorem _root_.ExteriorAlgebra.ιMulti_mul_ιMulti_mul_eq_neg_one_pow_smul {i j : ℕ}
    (u : Fin i → M) (v : Fin j → M) (x : _root_.ExteriorAlgebra R M) :
    _root_.ExteriorAlgebra.ιMulti R i u * (_root_.ExteriorAlgebra.ιMulti R j v * x) =
      (-1 : R) ^ (j * i) •
        (_root_.ExteriorAlgebra.ιMulti R j v * (_root_.ExteriorAlgebra.ιMulti R i u * x)) := by
  rw [← mul_assoc, TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, smul_mul_assoc,
    mul_assoc]

/-- Prepending a vector `m` to a pure wedge `v₀ ∧ ⋯ ∧ vₙ₋₁` in `ExteriorAlgebra R M` yields the
pure wedge of `Fin.cons m v`. -/
theorem _root_.ExteriorAlgebra.ι_mul_ιMulti (m : M) {n : ℕ} (v : Fin n → M) :
    _root_.ExteriorAlgebra.ι R m * _root_.ExteriorAlgebra.ιMulti R n v =
      _root_.ExteriorAlgebra.ιMulti R (n + 1) (Fin.cons m v) := by
  rw [_root_.ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, Matrix.vecTail, Fin.cons_comp_succ]

/-- Inside the exterior algebra, the image of the `n`th exterior power under the map induced by
`f` is the `n`th power of the degree-one image of the range of `f`. -/
theorem exteriorPower_map_map (n : ℕ) (f : M →ₗ[R] N) :
    (⋀[R]^n M).map (_root_.ExteriorAlgebra.map f).toLinearMap =
      ((LinearMap.range f).map (_root_.ExteriorAlgebra.ι R)) ^ n := by
  rw [_root_.ExteriorAlgebra.exteriorPower, Submodule.map_pow,
    _root_.ExteriorAlgebra.ι_range_map_map]

/-- The map of exterior algebras induced by a linear map preserves the exterior degree: it carries
`⋀ⁿ M` into `⋀ⁿ N`. -/
theorem _root_.LinearMap.exteriorAlgebra_map_mem_exteriorPower (f : M →ₗ[R] N) {n : ℕ}
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    _root_.ExteriorAlgebra.map f x ∈ ⋀[R]^n N := by
  simpa only [exteriorPower.coe_map] using (exteriorPower.map n f ⟨x, hx⟩).property

/-- A vector lies in the first exterior power. -/
theorem ι_mem_exteriorPower_one (m : M) : _root_.ExteriorAlgebra.ι R m ∈ ⋀[R]^1 M := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ m

/-- An element of the first exterior power is the vector `ExteriorAlgebra.ιInv` reads off from
it. -/
theorem ι_ιInv_of_mem_exteriorPower_one {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^1 M) :
    _root_.ExteriorAlgebra.ι R (_root_.ExteriorAlgebra.ιInv x) = x := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_one] at hx
  obtain ⟨m, rfl⟩ := hx
  rw [_root_.ExteriorAlgebra.ι_leftInverse]

/-- **Graded commutativity of the exterior algebra.** Elements of the `i`th and `j`th exterior
powers commute up to the sign `(-1) ^ (j * i)`. -/
theorem mul_eq_neg_one_pow_smul_mul_of_mem {i j : ℕ} {x y : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) : x * y = (-1 : R) ^ (j * i) • (y * x) := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ιMulti_mul_ιMulti_eq_neg_one_pow_smul u v
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h h' => rw [add_mul, h, h', mul_add, smul_add]
  | add_right _ _ _ _ _ _ h h' => rw [mul_add, h, h', add_mul, smul_add]
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc, h, mul_smul_comm, smul_comm]
  | smul_right r _ _ _ _ h => rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]

/-- **Elements of even exterior degree are central.** An element of `⋀ⁱ M` with `i` even commutes
with every element of the exterior algebra. -/
theorem mem_center_of_mem_of_even {i : ℕ} {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^i M)
    (hi : Even i) : x ∈ Subalgebra.center R (_root_.ExteriorAlgebra R M) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using _root_.ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r x
  | ι m =>
    rw [mul_eq_neg_one_pow_smul_mul_of_mem (ι_mem_exteriorPower_one m) hx,
      (hi.mul_right 1).neg_one_pow, one_smul]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

section WeightedTwoVectors

open scoped Function

/-- Any two weighted decomposable two-vectors commute in the exterior algebra. -/
theorem commute_smul_ιMulti_two (a b : R) (u₁ w₁ u₂ w₂ : M) :
    Commute (a • _root_.ExteriorAlgebra.ιMulti R 2 ![u₁, w₁])
      (b • _root_.ExteriorAlgebra.ιMulti R 2 ![u₂, w₂]) := by
  have hmem : a • _root_.ExteriorAlgebra.ιMulti R 2 ![u₁, w₁] ∈ ⋀[R]^2 M :=
    Submodule.smul_mem _ _ (exteriorPower.ιMulti R 2 ![u₁, w₁]).property
  exact Subalgebra.mem_center_iff.mp (mem_center_of_mem_of_even hmem even_two) _ |>.symm

/-- Every weighted decomposable two-vector squares to zero in the exterior algebra. -/
theorem smul_ιMulti_two_mul_self (a : R) (u w : M) :
    (a • _root_.ExteriorAlgebra.ιMulti R 2 ![u, w]) *
        (a • _root_.ExteriorAlgebra.ιMulti R 2 ![u, w]) = 0 := by
  rw [smul_mul_smul_comm, _root_.ExteriorAlgebra.ιMulti_mul_ιMulti]
  have h0 : _root_.ExteriorAlgebra.ιMulti R (2 + 2) (Fin.append ![u, w] ![u, w]) = 0 :=
    (_root_.ExteriorAlgebra.ιMulti R 4).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  rw [h0, smul_zero]

/-- The ordered product along `List.finRange r` of weighted consecutive pairs
`μ j • (v_{2j} ∧ v_{2j+1})` in the exterior algebra is `(∏ j, μ j) • (v₀ ∧ ⋯ ∧ v_{2r-1})`. -/
theorem prod_map_finRange_smul_ιMulti_two {r : ℕ} (μ : Fin r → R) (v : Fin (2 * r) → M) :
    ((List.finRange r).map fun j : Fin r ↦ μ j • _root_.ExteriorAlgebra.ιMulti R 2
        ![v ⟨2 * (j : ℕ), by omega⟩, v ⟨2 * (j : ℕ) + 1, by omega⟩]).prod =
      (∏ j : Fin r, μ j) • _root_.ExteriorAlgebra.ιMulti R (2 * r) v := by
  induction r with
  | zero =>
    simp [_root_.ExteriorAlgebra.ιMulti_zero_apply]
  | succ r ih =>
    let v' : Fin (2 * r) → M := v ∘ Fin.castAdd 2
    rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_map,
      List.map_singleton, List.prod_singleton]
    have hih : ((List.finRange r).map ((fun j : Fin (r + 1) ↦ μ j •
        _root_.ExteriorAlgebra.ιMulti R 2
          ![v ⟨2 * (j : ℕ), by omega⟩, v ⟨2 * (j : ℕ) + 1, by omega⟩]) ∘ Fin.castSucc)).prod =
        (∏ j : Fin r, μ j.castSucc) • _root_.ExteriorAlgebra.ιMulti R (2 * r) v' :=
      ih (μ ∘ Fin.castSucc) v'
    rw [hih, Fin.prod_univ_castSucc, smul_mul_smul_comm, _root_.ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    apply congrArg (_root_.ExteriorAlgebra.ιMulti R (2 * (r + 1)))
    have hpair : ![v ⟨2 * ↑(Fin.last r), by omega⟩, v ⟨2 * ↑(Fin.last r) + 1, by omega⟩] =
        v ∘ Fin.natAdd (2 * r) := by
      ext k
      fin_cases k <;> rfl
    rw [hpair]
    exact Fin.append_castAdd_natAdd

/-- The noncommutative product of `r` weighted consecutive pairs `μ j • (v_{2j} ∧ v_{2j+1})` in
the exterior algebra is `(∏ j, μ j) • (v₀ ∧ ⋯ ∧ v_{2r-1})`. -/
theorem noncommProd_univ_smul_ιMulti_two {r : ℕ} (μ : Fin r → R) (v : Fin (2 * r) → M)
    (hcomm : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).Pairwise
      (Commute on fun j : Fin r ↦ μ j • _root_.ExteriorAlgebra.ιMulti R 2
        ![v ⟨2 * (j : ℕ), by omega⟩, v ⟨2 * (j : ℕ) + 1, by omega⟩])) :
    (Finset.univ : Finset (Fin r)).noncommProd
        (fun j : Fin r ↦ μ j • _root_.ExteriorAlgebra.ιMulti R 2
          ![v ⟨2 * (j : ℕ), by omega⟩, v ⟨2 * (j : ℕ) + 1, by omega⟩]) hcomm =
      (∏ j : Fin r, μ j) • _root_.ExteriorAlgebra.ιMulti R (2 * r) v := by
  exact ((Finset.noncommProd_congr (List.toFinset_finRange r).symm (fun _ _ ↦ rfl) hcomm).trans
    (Finset.noncommProd_toFinset _ _ _ (List.nodup_finRange r))).trans
    (prod_map_finRange_smul_ιMulti_two μ v)

/-- The noncommutative product over an `r`-element subset `s` of `Fin n` of weighted consecutive
pairs `μ k • (v_{2k} ∧ v_{2k+1})` in the exterior algebra is `(∏ k ∈ s, μ k)` times the
`2r`-fold wedge product of the selected pairs
`v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s).doubleOrderEmb`. -/
theorem noncommProd_powersetCard_smul_ιMulti_two {n r : ℕ} (μ : Fin n → R) (v : Fin (2 * n) → M)
    (s : Set.powersetCard (Fin n) r)
    (hcomm : (s.val : Set (Fin n)).Pairwise (Commute on fun k : Fin n ↦
      μ k • _root_.ExteriorAlgebra.ιMulti R 2
        ![v ⟨2 * (k : ℕ), by omega⟩, v ⟨2 * (k : ℕ) + 1, by omega⟩])) :
    s.val.noncommProd (fun k : Fin n ↦ μ k • _root_.ExteriorAlgebra.ιMulti R 2
        ![v ⟨2 * (k : ℕ), by omega⟩, v ⟨2 * (k : ℕ) + 1, by omega⟩]) hcomm =
      (∏ k ∈ (s : Finset (Fin n)), μ k) •
        _root_.ExteriorAlgebra.ιMulti R (2 * r)
          (v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s).doubleOrderEmb) := by
  let e : Fin r ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
  have hs_eq : s.val = ((List.finRange r).map e).toFinset := by
    apply Finset.coe_injective
    rw [List.toFinset_map, List.toFinset_finRange, Fintype.coe_image_univ]
    dsimp only [e]
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (Finset.range_orderEmbOfFin s.val (Set.powersetCard.card_eq s)).symm
  have hnodup : ((List.finRange r).map e).Nodup := (List.nodup_finRange r).map e.injective
  have hprod := (Finset.noncommProd_congr hs_eq (fun _ _ ↦ rfl) hcomm).trans
    (Finset.noncommProd_toFinset _ _ _ hnodup)
  have hwt : ∏ j : Fin r, μ (e j) = ∏ k ∈ (s : Finset (Fin n)), μ k := by
    have himg : (Finset.univ.image e : Finset (Fin n)) = s.val := by
      rw [hs_eq, List.toFinset_map, List.toFinset_finRange]
    rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ e.injective h)]
  rw [hprod, List.map_map, ← hwt]
  simpa only [Function.comp_def, OrderEmbedding.doubleOrderEmb_even,
    OrderEmbedding.doubleOrderEmb_odd] using
    prod_map_finRange_smul_ιMulti_two (μ ∘ e) (v ∘ e.doubleOrderEmb)

/-- The `r`-th exterior power of a sum of `n` weighted decomposable two-vectors is `r!` times the
sum over `r`-element subsets `s` of `Fin n` of `(∏ k ∈ s, μ k)` times the `2r`-fold wedge product
of the selected pairs `v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s).doubleOrderEmb`. -/
theorem pow_sum_smul_ιMulti_two_powersetCard {n r : ℕ} (μ : Fin n → R) (v : Fin (2 * n) → M) :
    (∑ k : Fin n, μ k • _root_.ExteriorAlgebra.ιMulti R 2
        ![v ⟨2 * (k : ℕ), by omega⟩, v ⟨2 * (k : ℕ) + 1, by omega⟩]) ^ r =
      r.factorial • ∑ s : Set.powersetCard (Fin n) r, (∏ k ∈ (s : Finset (Fin n)), μ k) •
        _root_.ExteriorAlgebra.ιMulti R (2 * r)
          (v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s).doubleOrderEmb) := by
  have hcomm : Pairwise (Commute on fun k : Fin n ↦ μ k • _root_.ExteriorAlgebra.ιMulti R 2
      ![v ⟨2 * (k : ℕ), by omega⟩, v ⟨2 * (k : ℕ) + 1, by omega⟩]) :=
    fun _ _ _ ↦ commute_smul_ιMulti_two _ _ _ _ _ _
  rw [Finset.sum_pow_of_pairwise_commute_of_mul_self_eq_zero Finset.univ _ hcomm
    (fun k _ ↦ smul_ιMulti_two_mul_self _ _ _) r,
    ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard r)]
  congr 1
  refine Fintype.sum_equiv (Set.equivOfEq (Set.powersetCard.coe_finset (Fin n) r).symm) _ _
    fun s ↦ ?_
  have hs : s.val = ((Set.equivOfEq (Set.powersetCard.coe_finset (Fin n) r).symm s :
      Set.powersetCard (Fin n) r) : Finset (Fin n)) := (rfl)
  rw [Finset.noncommProd_congr hs (fun _ _ ↦ rfl)]
  exact noncommProd_powersetCard_smul_ιMulti_two μ v
    (Set.equivOfEq (Set.powersetCard.coe_finset (Fin n) r).symm s) _

/-- The `r`-th exterior power of a sum of `r` weighted decomposable two-vectors is `r!` times the
product of the weights times the `2r`-fold wedge product of the frame. -/
theorem pow_sum_smul_ιMulti_two {r : ℕ} (μ : Fin r → R) (v : Fin (2 * r) → M) :
    (∑ j : Fin r, μ j • _root_.ExteriorAlgebra.ιMulti R 2
        ![v ⟨2 * (j : ℕ), by omega⟩, v ⟨2 * (j : ℕ) + 1, by omega⟩]) ^ r =
      r.factorial • ((∏ j : Fin r, μ j) • _root_.ExteriorAlgebra.ιMulti R (2 * r) v) := by
  rw [pow_sum_smul_ιMulti_two_powersetCard]
  congr 1
  let s₀ : Set.powersetCard (Fin r) r := ⟨Finset.univ, by simp⟩
  have huniq (s : Set.powersetCard (Fin r) r) : s = s₀ := by
    apply Subtype.ext
    simpa [s₀] using Finset.eq_univ_of_card (s : Finset (Fin r))
      ((Set.powersetCard.card_eq s).trans (Fintype.card_fin r).symm)
  rw [Fintype.sum_eq_single s₀ (fun s hs ↦ absurd (huniq s) hs)]
  let e : Fin r ↪o Fin r := Set.powersetCard.ofFinEmbEquiv.symm s₀
  have he_id (j : Fin r) : e j = j := by
    have : NeZero r := ⟨j.pos.ne'⟩
    have h1 := (Fin.val_strictMono.comp e.strictMono).add_sub_le_nat (Fin.zero_le j)
    have h2 := (Fin.val_strictMono.comp e.strictMono).add_sub_le_nat
      (Fin.le_def.2 (Nat.le_sub_one_of_lt j.isLt) : j ≤ ⟨r - 1, Nat.sub_lt j.pos zero_lt_one⟩)
    have _ := (e ⟨r - 1, Nat.sub_lt j.pos zero_lt_one⟩).isLt
    have h0 : ((0 : Fin r) : ℕ) = 0 := Fin.val_zero _
    simp only [Function.comp_apply, h0, Nat.sub_zero] at h1 h2
    exact Fin.ext (by omega)
  have hv : v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s₀).doubleOrderEmb = v :=
    funext fun i ↦ congrArg v <| Fin.ext <| by
      rw [OrderEmbedding.doubleOrderEmb_apply_val, he_id, Nat.div_add_mod]
  rw [hv]

end WeightedTwoVectors

/-- Left multiplication by a vector raises the exterior degree by one: it carries the `n`-th
exterior power into the `(n + 1)`-th. -/
theorem ι_mul_mem_exteriorPower (m : M) {n : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) :
    _root_.ExteriorAlgebra.ι R m * x ∈ ⋀[R]^(n + 1) M := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) hx

/-- Every basis element `b.ExteriorAlgebra S` of `ExteriorAlgebra R M` lies in the homogeneous
exterior power `⋀[R]^S.card M` of degree `S.card`. -/
theorem _root_.ExteriorAlgebra.basis_mem_exteriorPower {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (S : Finset I) :
    b.ExteriorAlgebra S ∈ ⋀[R]^S.card M := by
  rw [_root_.ExteriorAlgebra.basis_eq_coe_basis b ⟨S, rfl⟩]
  exact (b.exteriorPower S.card ⟨S, rfl⟩).property

/-- Two semilinear maps out of `ExteriorAlgebra R M` that agree on all homogeneous exterior powers
`⋀[R]^p M` are equal. -/
theorem linearMap_ext_exteriorPower {S P : Type*} [Semiring S] [AddCommMonoid P] [Module S P]
    {σ : R →+* S} {f g : _root_.ExteriorAlgebra R M →ₛₗ[σ] P}
    (h : ∀ {p : ℕ} (x : ⋀[R]^p M), f x = g x) : f = g := by
  refine LinearMap.ext fun s ↦ ?_
  induction s using DirectSum.Decomposition.inductionOn fun p ↦ ⋀[R]^p M with
  | zero => simp
  | add s₁ s₂ hs₁ hs₂ => simp [hs₁, hs₂]
  | @homogeneous p s => exact h s

/-- Two bilinear or sesquilinear maps `ExteriorAlgebra R M →ₛₗ[σ₁] ExteriorAlgebra R M →ₛₗ[σ₂] P`
that agree on all homogeneous pairs `⋀[R]^p M × ⋀[R]^q M` are equal. -/
theorem linearMap_ext₂_exteriorPower {S₁ S₂ P : Type*} [Semiring S₁] [Semiring S₂]
    [AddCommMonoid P] [Module S₁ P] [Module S₂ P] [SMulCommClass S₂ S₁ P]
    {σ₁ : R →+* S₁} {σ₂ : R →+* S₂}
    {F G : _root_.ExteriorAlgebra R M →ₛₗ[σ₁] _root_.ExteriorAlgebra R M →ₛₗ[σ₂] P}
    (h : ∀ {p q : ℕ} (x : ⋀[R]^p M) (y : ⋀[R]^q M), F x y = G x y) : F = G :=
  linearMap_ext_exteriorPower fun x ↦ linearMap_ext_exteriorPower fun y ↦ h x y

/-- Exterior multiplication `v ↦ m ∧ v` by a vector `m`, from the `n`-th exterior power to the
`(n + 1)`-th. Mathlib's `exteriorPower.wedge R M 1 n` is the same product with values in degree
`1 + n`, which is not definitionally `n + 1`; this form composes with maps out of `⋀ⁿ⁺¹ M`. -/
def wedgeLeft (m : M) (n : ℕ) : ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R m)).restrict fun _ hx ↦
    ι_mul_mem_exteriorPower m hx

/-- `wedgeLeft m n` is left multiplication by `ι R m` in the exterior algebra. -/
@[simp]
theorem coe_wedgeLeft_apply (m : M) (n : ℕ) (x : ⋀[R]^n M) :
    (wedgeLeft m n x : _root_.ExteriorAlgebra R M) = _root_.ExteriorAlgebra.ι R m * x :=
  (rfl)

/-- `wedgeLeft m n` prepends `m` to a wedge product of vectors: `m ∧ (v₀ ∧ ⋯ ∧ vₙ₋₁)`. -/
@[simp]
theorem wedgeLeft_ιMulti (m : M) (n : ℕ) (v : Fin n → M) :
    wedgeLeft m n (exteriorPower.ιMulti R n v) = exteriorPower.ιMulti R (n + 1) (Fin.cons m v) := by
  ext
  simp [_root_.ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]

/-- Wedging twice with the same vector gives zero, `m ∧ m ∧ v = 0`: exterior multiplication by `m`
is a differential on the exterior powers. -/
@[simp]
theorem wedgeLeft_comp_wedgeLeft (m : M) (n : ℕ) :
    wedgeLeft (R := R) m (n + 1) ∘ₗ wedgeLeft m n = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [← mul_assoc]

variable (R M) in
/-- Exterior multiplication `(m, v) ↦ m ∧ v` as a bilinear map, linear in the vector `m` as well
as in `v`. -/
def wedgeLeftₗ (n : ℕ) : M →ₗ[R] ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  LinearMap.mk₂ R (fun m x ↦ wedgeLeft m n x)
    (fun _ _ _ ↦ Subtype.ext <| by simp [add_mul])
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)

@[simp]
theorem wedgeLeftₗ_apply (n : ℕ) (m : M) : wedgeLeftₗ R M n m = wedgeLeft m n :=
  (rfl)

end ExteriorAlgebra

namespace exteriorPower

section

/-- A positive exterior power of an infinite-rank free module over a nontrivial commutative ring is
not finitely generated: it has a basis indexed by the `n`-element subsets of a basis index set. -/
theorem _root_.exteriorPower.not_finite_of_not_finite {R V : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V] [Module R V] [Module.Free R V] (hV : ¬ Module.Finite R V) {n : ℕ}
    (hn : n ≠ 0) : ¬ Module.Finite R (⋀[R]^n V) := by
  intro h
  classical
  have ⟨I, b⟩ := Module.Free.exists_basis R V
  have : Infinite I := by
    by_contra hI
    have := not_infinite_iff_finite.1 hI
    exact hV (Module.Finite.of_basis b)
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have : NeZero n := ⟨hn⟩
  have := Module.Finite.finite_basis (b.exteriorPower n)
  exact not_finite (Set.powersetCard I n)

end

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Over a field, the image of the `n`th exterior power of `V` under the map induced by an
injective linear map has dimension `(dim V).choose n`. For an infinite-dimensional `V`, where
`Module.finrank` takes the junk value `0`, both sides are `1` in degree `0` and `0` otherwise. -/
theorem finrank_range_map {f : V →ₗ[K] W} (hf : Function.Injective f) (n : ℕ) :
    Module.finrank K (LinearMap.range (_root_.exteriorPower.map n f)) =
      (Module.finrank K V).choose n := by
  rw [LinearMap.finrank_range_of_inj (_root_.exteriorPower.map_injective_field hf)]
  by_cases hV : Module.Finite K V
  · exact _root_.exteriorPower.finrank_eq K V n
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [(_root_.exteriorPower.zeroEquiv K V).finrank_eq, Module.finrank_self,
      Nat.choose_zero_right]
  · rw [Module.finrank_of_not_finite (_root_.exteriorPower.not_finite_of_not_finite hV hn.ne'),
      Module.finrank_of_not_finite hV, Nat.choose_eq_zero_of_lt hn]

/-- Over a field, a vector lies in the span of a linearly independent family of `n` vectors exactly
when its product with the exterior product of the family vanishes in the exterior algebra. -/
theorem mem_span_range_iff_ι_mul_ιMulti_eq_zero {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent K v) (w : V) :
    w ∈ Submodule.span K (Set.range v) ↔
      _root_.ExteriorAlgebra.ι K w * (_root_.exteriorPower.ιMulti K n v : ExteriorAlgebra K V) =
        0 := by
  have hcons : w ∈ Submodule.span K (Set.range v) ↔
      ¬LinearIndependent K (Fin.cons w v : Fin (n + 1) → V) := by
    rw [linearIndependent_finCons]
    tauto
  rw [hcons, ← _root_.exteriorPower.ιMulti_ne_zero_iff, not_not, ← ZeroMemClass.coe_eq_zero,
    _root_.exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_succ_apply,
    _root_.exteriorPower.ιMulti_apply_coe]
  simp [Matrix.vecTail, Function.comp_def]

/-- If `v₁, …, vₙ` span `M`, then the wedge `v₁ ∧ ⋯ ∧ vₙ` spans `⋀ⁿ M`. -/
theorem span_singleton_ιMulti_eq_top_of_span_eq_top [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} {v : Fin n → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span R {_root_.exteriorPower.ιMulti R n v} = ⊤ := by
  refine eq_top_iff.2 ((_root_.exteriorPower.ιMulti_family_span_of_span R (n := n) hv).symm.le.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨s, rfl⟩
  rw [_root_.exteriorPower.ιMulti_family_eq_ιMulti]
  exact Submodule.mem_span_singleton_self _

/-- Over a field, `n` vectors of an `n`-dimensional vector space span it exactly when their wedge
spans `⋀ⁿ V`. -/
theorem span_singleton_ιMulti_eq_top_iff [Module.Finite K V] {n : ℕ}
    (hV : Module.finrank K V = n) (v : Fin n → V) :
    Submodule.span K {_root_.exteriorPower.ιMulti K n v} = ⊤ ↔
      Submodule.span K (Set.range v) = ⊤ := by
  refine ⟨fun h ↦ ?_, span_singleton_ιMulti_eq_top_of_span_eq_top⟩
  -- `⋀ⁿ V` is nonzero: it contains the wedge of a basis
  let b := Module.finBasisOfFinrankEq K V hV
  have hne : _root_.exteriorPower.ιMulti K n v ≠ 0 := by
    intro h0
    rw [h0, Set.singleton_zero, Submodule.span_zero] at h
    exact (_root_.exteriorPower.ιMulti_ne_zero_iff (⇑b)).2 b.linearIndependent
      (Submodule.eq_bot_iff _ |>.1 h.symm _ Submodule.mem_top)
  exact ((_root_.exteriorPower.ιMulti_ne_zero_iff v).1 hne).span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, hV])

end exteriorPower

end TauCeti

/-! ### Exterior powers of a `k`-vector -/

namespace exteriorPower

section Pow

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- The `r`-th exterior power `x ^ r` of a `k`-vector `x ∈ ⋀[R]^k M`, packaged as an element of
`⋀[R]^(k * r) M`. -/
protected def pow {k : ℕ} (x : ⋀[R]^k M) (r : ℕ) : ⋀[R]^(k * r) M :=
  ⟨(x : ExteriorAlgebra R M) ^ r, by
    simpa only [ExteriorAlgebra.exteriorPower, pow_mul] using Submodule.pow_mem_pow _ x.property r⟩

/-- Coercing `exteriorPower.pow x r` to `ExteriorAlgebra R M` yields
`(x : ExteriorAlgebra R M) ^ r`. -/
@[simp]
protected theorem coe_pow {k : ℕ} (x : ⋀[R]^k M) (r : ℕ) :
    ((exteriorPower.pow x r : ⋀[R]^(k * r) M) : ExteriorAlgebra R M) =
      (x : ExteriorAlgebra R M) ^ r :=
  (rfl)

/-- The zeroth exterior power `x ^ 0` is the empty exterior product `ιMulti R 0 ![]`. -/
@[simp]
protected theorem pow_zero {k : ℕ} (x : ⋀[R]^k M) :
    exteriorPower.pow x 0 = ιMulti R 0 ![] :=
  Subtype.ext (by simp [ExteriorAlgebra.ιMulti_zero_apply])

/-- The `(r + 1)`-st exterior power `x ^ (r + 1)` is the wedge product of `x ^ r` with `x`. -/
protected theorem pow_succ {k : ℕ} (x : ⋀[R]^k M) (r : ℕ) :
    exteriorPower.pow x (r + 1) = wedge R M (k * r) k (exteriorPower.pow x r) x :=
  Subtype.ext (by simp [_root_.pow_succ])

/-- Induced maps on exterior powers commute with `exteriorPower.pow`. -/
@[simp]
protected theorem map_pow {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    {k : ℕ} (x : ⋀[R]^k M) (r : ℕ) :
    map (k * r) f (exteriorPower.pow x r) = exteriorPower.pow (map k f x) r := by
  apply Subtype.ext
  simp [coe_map, _root_.map_pow]

/-- The `r`-th exterior power of a sum of `n` weighted decomposable two-vectors in `⋀² M` is `r!`
times the sum over `r`-element subsets `s` of `Fin n` of `(∏ k ∈ s, μ k)` times the `2r`-fold wedge
product of the selected pairs `v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s).doubleOrderEmb`. -/
theorem pow_sum_smul_ιMulti_two_powersetCard {n r : ℕ} (μ : Fin n → R) (v : Fin (2 * n) → M) :
    exteriorPower.pow (∑ k : Fin n, μ k • ιMulti R 2
        ![v ⟨2 * (k : ℕ), by omega⟩, v ⟨2 * (k : ℕ) + 1, by omega⟩]) r =
      r.factorial • ∑ s : Set.powersetCard (Fin n) r, (∏ k ∈ (s : Finset (Fin n)), μ k) •
        ιMulti R (2 * r) (v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s).doubleOrderEmb) := by
  apply Subtype.ext
  simp only [exteriorPower.coe_pow, Submodule.coe_sum, SetLike.val_smul, ιMulti_apply_coe,
    TauCeti.ExteriorAlgebra.pow_sum_smul_ιMulti_two_powersetCard, AddSubmonoidClass.coe_nsmul]

/-- Over a field `K` in which `(r.factorial : K) ≠ 0`, the divided `r`-th exterior power of a sum
of `n` weighted decomposable two-vectors in `⋀² V` is the sum over `r`-element subsets `s` of
`Fin n` of `(∏ k ∈ s, μ k)` times the `2r`-fold wedge product of the selected pairs. -/
theorem inv_factorial_smul_pow_sum_smul_ιMulti_two_powersetCard {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n r : ℕ} (hr : (r.factorial : K) ≠ 0) (μ : Fin n → K)
    (v : Fin (2 * n) → V) :
    (r.factorial : K)⁻¹ • exteriorPower.pow (∑ k : Fin n, μ k • ιMulti K 2
        ![v ⟨2 * (k : ℕ), by omega⟩, v ⟨2 * (k : ℕ) + 1, by omega⟩]) r =
      ∑ s : Set.powersetCard (Fin n) r, (∏ k ∈ (s : Finset (Fin n)), μ k) •
        ιMulti K (2 * r) (v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s).doubleOrderEmb) := by
  rw [pow_sum_smul_ιMulti_two_powersetCard, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hr, one_smul]

/-- The `r`-th exterior power of a sum of `r` weighted decomposable two-vectors in `⋀² M` is `r!`
times the product of the weights times the `2r`-fold wedge product of the frame. -/
theorem pow_sum_smul_ιMulti_two {r : ℕ} (μ : Fin r → R) (v : Fin (2 * r) → M) :
    exteriorPower.pow (∑ j : Fin r, μ j • ιMulti R 2
        ![v ⟨2 * (j : ℕ), by omega⟩, v ⟨2 * (j : ℕ) + 1, by omega⟩]) r =
      r.factorial • ((∏ j : Fin r, μ j) • ιMulti R (2 * r) v) := by
  apply Subtype.ext
  simp only [exteriorPower.coe_pow, Submodule.coe_sum, SetLike.val_smul, ιMulti_apply_coe,
    TauCeti.ExteriorAlgebra.pow_sum_smul_ιMulti_two, AddSubmonoidClass.coe_nsmul]

/-- Over a field `K` in which `(r.factorial : K) ≠ 0`, the divided `r`-th exterior power of a sum
of `r` weighted decomposable two-vectors in `⋀² V` is `(∏ j, μ j) • (v₀ ∧ ⋯ ∧ v_{2r-1})`. -/
theorem inv_factorial_smul_pow_sum_smul_ιMulti_two {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {r : ℕ} (hr : (r.factorial : K) ≠ 0) (μ : Fin r → K)
    (v : Fin (2 * r) → V) :
    (r.factorial : K)⁻¹ • exteriorPower.pow (∑ j : Fin r, μ j • ιMulti K 2
        ![v ⟨2 * (j : ℕ), by omega⟩, v ⟨2 * (j : ℕ) + 1, by omega⟩]) r =
      (∏ j : Fin r, μ j) • ιMulti K (2 * r) v := by
  rw [pow_sum_smul_ιMulti_two, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hr, one_smul]

end Pow

end exteriorPower
