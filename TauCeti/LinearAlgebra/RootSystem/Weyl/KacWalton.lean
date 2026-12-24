/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TensorMultiplicity
import TauCeti.Data.Finsupp.Coset

/-!
# The Kac–Walton formula for a root datum

Let `P` be a root datum with base `b`, weight lattice `M` and Weyl group `W`, and let `T` be a
subgroup of `M` stable under `W`. The group `W ⋉ T` acts on `M` by `(w, t) ⬝ x = w ⬝ x + t`, with
the dot action of `RootPairing.latticeDotAction`. For `T` the lattice spanned by the multiples
`ℓ_β β` of the roots, this is the dot action of the level-`ℓ` affine Weyl group. This file does for
`W ⋉ T` what `TauCeti.LinearAlgebra.RootSystem.Weyl.TensorMultiplicity` does for `W`.

The **folded alternatization** `J_T(f)` (`RootPairing.foldedAlternatization`) is the image in
`ℤ[M ⧸ T]` of the dot alternatization `J(f)`. Its coefficient at the class of `ν` is the alternating
sum over `W ⋉ T`

`[ν] J_T(f) = ∑_{w ∈ W} sgn(w) ∑_{t ∈ T} [e^{w ⬝ ν + t}] f`

(`RootPairing.coeff_foldedAlternatization`). The element `J_T(e^x)` is alternating in `x`:
`J_T(e^{w ⬝ x + t}) = sgn(w) J_T(e^x)` (`RootPairing.foldedAlternatization_single_latticeDotAction`,
`RootPairing.foldedAlternatization_single_add`). The sums over `T` are finite, since `f` has finite
support. As `ℤ[M] → ℤ[M ⧸ T]` is a ring homomorphism and `J(f) = Δ f` for Weyl-invariant `f`, the
Weyl-invariant elements with `J_T(f) = 0` form an ideal of the ring `ℤ[M]^W`, the **fusion ideal**
(`RootPairing.fusionIdeal`).

Let `χ(λ)` be the Weyl character of `λ` (`RootPairing.weylCharacter`). Then `J_T(χ(λ)) = J_T(e^λ)`
(`RootPairing.foldedAlternatization_weylCharacter`), so `J_T(χ(λ))` is alternating in `λ`
(`RootPairing.foldedAlternatization_weylCharacter_of_sub_mem`). Let `g` be Weyl invariant. The
**Kac–Walton formula** has two forms:

* `[ν] J_T(χ(λ) g) = ∑_{w, t} sgn(w) [e^{w ⬝ ν + t - λ}] g`, a sum of coefficients of `g`,
  which are weight multiplicities if `g` is a character
  (`RootPairing.coeff_foldedAlternatization_weylCharacter_mul`);
* `[ν] J_T(f) = ∑_{w, t} sgn(w) N(w ⬝ ν + t)`, for every `f`, where `N(κ)` is the coefficient
  `[e^κ] J(f)` for dominant `κ` and `0` otherwise
  (`RootPairing.coeff_foldedAlternatization_eq_sum_dominant`). If `f` is Weyl invariant, `N(κ)` is
  the coefficient of `χ(κ)` in the expansion of `f` in Weyl characters of dominant weights; for
  `f = χ(λ) χ(μ)` with `λ` and `μ` dominant it is a tensor product multiplicity.

Let `C` be a transversal of the free orbits of `W ⋉ T`, that is, of the orbits with trivial
stabilizers, and suppose that on every other orbit some element of sign `-1` has a fixed point
(`RootPairing.IsFreeDotTransversal`). Then the classes of the Weyl characters of the weights in `C`
form a basis of the **fusion ring** `ℤ[M]^W ⧸ (fusion ideal)`, and the coordinates of the class of
`f` are the coefficients `[ν] J_T(f)` (`RootPairing.fusionBasis`). So the Kac–Walton formula gives
the structure constants of the fusion ring (`RootPairing.fusionBasis_repr_mul`).

This file is about characters only. It does not show that the weights of the level-`ℓ` alcove form
such a set `C`, and it does not compare the structure constants with the multiplicities in a fusion
category of tilting modules.

## References

* V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Exercise 13.35.
* M. A. Walton, *Fusion rules in Wess–Zumino–Witten models*, Nuclear Phys. B 340 (1990), 777–790.
* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §5.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced] [Fintype P.weylGroup] (T : AddSubgroup M)

/-! ### The folded alternatization -/

/-- **The folded alternatization** `J_T(f)`: the image in `ℤ[M ⧸ T]` of the dot alternatization of
`f`. It is the alternating sum over `W ⋉ T` (`RootPairing.coeff_foldedAlternatization`). -/
def foldedAlternatization : AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ (M ⧸ T) :=
  (mapDomainRingHom ℤ (QuotientAddGroup.mk' T)).toIntAlgHom.toLinearMap ∘ₗ dotAlternatization P b

/-- The defining formula of `RootPairing.foldedAlternatization`. -/
theorem foldedAlternatization_apply (f : AddMonoidAlgebra ℤ M) :
    foldedAlternatization P b T f =
      mapDomainRingHom ℤ (QuotientAddGroup.mk' T) (dotAlternatization P b f) := (rfl)

/-- The folded alternatization of `e^x` is the alternating sum of the classes of the `w ⬝ x`. -/
theorem foldedAlternatization_single (x : M) :
    foldedAlternatization P b T (single x 1) = ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
      single ((latticeDotAction P b w x : M) : M ⧸ T) 1 := by
  rw [foldedAlternatization_apply, dotAlternatization_single, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul, mapDomainRingHom_apply, mapDomain_single, QuotientAddGroup.mk'_apply,
    latticeDotAction_def]

variable {T} in
/-- If `T` is stable under `W`, then `J_T(e^{x + t}) = J_T(e^x)` for `t ∈ T`. -/
theorem foldedAlternatization_single_add (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) {t : M}
    (ht : t ∈ T) (x : M) :
    foldedAlternatization P b T (single (x + t) 1) = foldedAlternatization P b T (single x 1) := by
  rw [foldedAlternatization_single, foldedAlternatization_single]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [latticeDotAction_add, QuotientAddGroup.mk_add_of_mem _ (hT w t ht)]

/-- `J_T(e^{w ⬝ x}) = sgn(w) J_T(e^x)`. -/
@[simp]
theorem foldedAlternatization_single_latticeDotAction (w : P.weylGroup) (x : M) :
    foldedAlternatization P b T (single (latticeDotAction P b w x) 1) =
      (weylSign P b w : ℤ) • foldedAlternatization P b T (single x 1) := by
  rw [foldedAlternatization_apply, foldedAlternatization_apply,
    dotAlternatization_single_latticeDotAction, map_zsmul]

/-- **The coefficients of the folded alternatization are alternating sums over `W ⋉ T`**:
`[ν] J_T(f) = ∑_w sgn(w) ∑_{t ∈ T} [e^{w ⬝ ν + t}] f`. -/
theorem coeff_foldedAlternatization (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T)
    (f : AddMonoidAlgebra ℤ M) (ν : M) :
    (foldedAlternatization P b T f).coeff (ν : M ⧸ T) =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
        ∑ᶠ t : T, f.coeff (latticeDotAction P b w ν + t) := by
  -- `w` permutes `T`.
  let e (w : P.weylGroup) : T ≃ T :=
    { toFun t := ⟨w • (t : M), hT w t t.property⟩
      invFun t := ⟨w⁻¹ • (t : M), hT w⁻¹ t t.property⟩
      left_inv t := by simp
      right_inv t := by simp }
  rw [foldedAlternatization_apply, mapDomainRingHom_apply, coeff_mapDomain,
    QuotientAddGroup.coe_mk', Finsupp.mapDomain_quotientAddGroupMk_apply]
  simp only [coeff_dotAlternatization]
  rw [finsum_sum_comm _ _ fun w _ ↦ ?_]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← mul_finsum]
    simp only [latticeDotAction_add]
    exact congrArg _ (finsum_comp_equiv (e w) (f := fun t : T ↦
      f.coeff (latticeDotAction P b w ν + t)))
  · refine (((f.coeff.finite_support_comp_add_subtype T (latticeDotAction P b w ν)).preimage
      (e w).injective.injOn)).subset fun t ht ↦ ?_
    simp only [Function.mem_support, latticeDotAction_add] at ht
    exact right_ne_zero_of_mul ht

variable {P b} in
/-- For a Weyl-invariant `f`, the folded alternatization `J_T(f)` is the image of `Δ f`: the product
of the images in `ℤ[M ⧸ T]` of the Weyl denominator and of `f`. -/
theorem _root_.TauCeti.IsWeylInvariant.foldedAlternatization_eq {f : AddMonoidAlgebra ℤ M}
    (hf : IsWeylInvariant P f) :
    foldedAlternatization P b T f =
      mapDomainRingHom ℤ (QuotientAddGroup.mk' T) (weylDenominator P b) *
        mapDomainRingHom ℤ (QuotientAddGroup.mk' T) f := by
  rw [foldedAlternatization_apply, hf.dotAlternatization_eq_weylDenominator_mul, map_mul]

/-- The Weyl character `χ(λ)` and `e^λ` have the same folded alternatization, since
`Δ χ(λ) = J(e^λ)`. -/
@[simp]
theorem foldedAlternatization_weylCharacter (lam : M) :
    foldedAlternatization P b T (weylCharacter P b lam) =
      foldedAlternatization P b T (single lam 1) := by
  rw [(isWeylInvariant_weylCharacter P b lam).foldedAlternatization_eq, ← map_mul,
    weylDenominator_mul_weylCharacter, foldedAlternatization_apply]

variable {T} in
/-- If `T` is stable under `W`, then `J_T(χ(λ + t)) = J_T(χ(λ))` for `t ∈ T`. -/
theorem foldedAlternatization_weylCharacter_add (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T)
    {t : M} (ht : t ∈ T) (lam : M) :
    foldedAlternatization P b T (weylCharacter P b (lam + t)) =
      foldedAlternatization P b T (weylCharacter P b lam) := by
  rw [foldedAlternatization_weylCharacter, foldedAlternatization_weylCharacter,
    foldedAlternatization_single_add P b hT ht]

/-- `J_T(χ(w ⬝ λ)) = sgn(w) J_T(χ(λ))`. -/
theorem foldedAlternatization_weylCharacter_latticeDotAction (w : P.weylGroup) (lam : M) :
    foldedAlternatization P b T (weylCharacter P b (latticeDotAction P b w lam)) =
      (weylSign P b w : ℤ) • foldedAlternatization P b T (weylCharacter P b lam) := by
  rw [foldedAlternatization_weylCharacter, foldedAlternatization_weylCharacter,
    foldedAlternatization_single_latticeDotAction]

variable {T} in
/-- **The folded alternatization of Weyl characters is alternating under `W ⋉ T`**:
if `T` is stable under `W`, then `J_T(χ(w ⬝ λ + t)) = sgn(w) J_T(χ(λ))` for `t ∈ T`. This is stated
for a weight `μ` congruent to `w ⬝ λ` modulo `T`. -/
theorem foldedAlternatization_weylCharacter_of_sub_mem
    (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) {w : P.weylGroup} {lam μ : M}
    (h : latticeDotAction P b w lam - μ ∈ T) :
    foldedAlternatization P b T (weylCharacter P b μ) =
      (weylSign P b w : ℤ) • foldedAlternatization P b T (weylCharacter P b lam) := by
  rw [← foldedAlternatization_weylCharacter_latticeDotAction,
    ← foldedAlternatization_weylCharacter_add P b hT h μ, add_sub_cancel]

/-! ### The Kac–Walton formula -/

section KacWalton

variable {P b} {g : AddMonoidAlgebra ℤ M}

/-- **The Kac–Walton formula, in terms of the coefficients of a factor**: if `g` is Weyl invariant,
then `[ν] J_T(χ(λ) g) = ∑_w sgn(w) ∑_{t ∈ T} [e^{w ⬝ ν + t - λ}] g`. If `g` is a character, these
coefficients are its weight multiplicities. -/
theorem coeff_foldedAlternatization_weylCharacter_mul
    (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) (hg : IsWeylInvariant P g) (lam ν : M) :
    (foldedAlternatization P b T (weylCharacter P b lam * g)).coeff (ν : M ⧸ T) =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
        ∑ᶠ t : T, g.coeff (latticeDotAction P b w ν + t - lam) := by
  rw [foldedAlternatization_apply, hg.dotAlternatization_weylCharacter_mul,
    ← foldedAlternatization_apply, coeff_foldedAlternatization P b T hT]
  simp only [coeff_single_mul_apply, one_mul, neg_add_eq_sub]

open scoped Classical in
/-- **The Kac–Walton formula**: `[ν] J_T(f) = ∑_w sgn(w) ∑_{t ∈ T} N(w ⬝ ν + t)`, where `N(κ)` is
the coefficient `[e^κ] J(f)` if `κ` is dominant, and `0` otherwise. If `f` is Weyl invariant, `N(κ)`
is the coefficient of `χ(κ)` in the expansion of `f` in Weyl characters of dominant weights
(`TauCeti.IsWeylInvariant.eq_sum_coeff_dotAlternatization_smul_weylCharacter`). -/
theorem coeff_foldedAlternatization_eq_sum_dominant
    (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) (f : AddMonoidAlgebra ℤ M) (ν : M) :
    (foldedAlternatization P b T f).coeff (ν : M ⧸ T) =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
        ∑ᶠ t : T, if latticeDotAction P b w ν + t ∈ dominantChamber P b then
          (dotAlternatization P b f).coeff (latticeDotAction P b w ν + t) else 0 := by
  -- `f` and the sum `h` of the `N(κ) e^κ` have the same alternatization.
  set h : AddMonoidAlgebra ℤ M :=
    ofCoeff ((dotAlternatization P b f).coeff.filter (· ∈ dominantChamber P b)) with hh
  have hJ : dotAlternatization P b f = dotAlternatization P b h := by
    rw [hh, Finsupp.filter_eq_sum, ofCoeff_sum, map_sum]
    refine (dotAlternatization_eq_sum P b f).trans (Finset.sum_congr rfl fun κ _ ↦ ?_)
    rw [ofCoeff_single, ← map_zsmul, smul_single, smul_eq_mul, mul_one]
  have hJT : foldedAlternatization P b T f = foldedAlternatization P b T h := by
    rw [foldedAlternatization_apply, foldedAlternatization_apply, hJ]
  rw [hJT, coeff_foldedAlternatization P b T hT]
  simp only [hh, coeff_ofCoeff, Finsupp.filter_apply]

end KacWalton

/-! ### The fusion ideal -/

/-- **The fusion ideal**: the ideal of the ring `ℤ[M]^W` of the elements `f` with `J_T(f) = 0`
(`RootPairing.mem_fusionIdeal_iff`), that is, with `Δ f = 0` in `ℤ[M ⧸ T]`. -/
def fusionIdeal : Ideal (FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup) :=
  (Submodule.span (AddMonoidAlgebra ℤ (M ⧸ T))
    {mapDomainRingHom ℤ (QuotientAddGroup.mk' T) (weylDenominator P b)}).annihilator.comap
      ((mapDomainRingHom ℤ (QuotientAddGroup.mk' T)).comp
        (FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup).subtype)

/-- A Weyl-invariant element lies in the fusion ideal exactly when its folded alternatization
vanishes. -/
@[simp]
theorem mem_fusionIdeal_iff {f : FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup} :
    f ∈ fusionIdeal P b T ↔ foldedAlternatization P b T (f : AddMonoidAlgebra ℤ M) = 0 := by
  rw [IsWeylInvariant.foldedAlternatization_eq T f.property,
    mul_comm (mapDomainRingHom ℤ (QuotientAddGroup.mk' T) (weylDenominator P b))]
  simp only [fusionIdeal, Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, smul_eq_mul,
    RingHom.comp_apply, Subring.subtype_apply]

/-! ### The basis of Weyl characters -/

/-- **The coefficients of the folded alternatization transform by the sign** under the dot
action. -/
theorem coeff_foldedAlternatization_latticeDotAction
    (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) (f : AddMonoidAlgebra ℤ M) (w : P.weylGroup)
    (ν : M) :
    (foldedAlternatization P b T f).coeff ((latticeDotAction P b w ν : M) : M ⧸ T) =
      (weylSign P b w : ℤ) * (foldedAlternatization P b T f).coeff (ν : M ⧸ T) := by
  rw [coeff_foldedAlternatization P b T hT, coeff_foldedAlternatization P b T hT, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun v ↦ ?_
  rw [Equiv.coe_mulRight, latticeDotAction_mul, map_mul, Units.val_mul]
  generalize (∑ᶠ t : T, f.coeff _) = c
  linear_combination (-(weylSign P b v : ℤ) * c) * Int.units_coe_mul_self (weylSign P b w)

/-- **A transversal of the free orbits of the dot action of `W ⋉ T`**, when every other orbit has a
fixed point of an element of sign `-1`: the weights of `C` have trivial stabilizers and lie in
different orbits, and every weight whose orbit does not meet `C` is fixed by an element of `W ⋉ T`
of sign `-1`. -/
structure IsFreeDotTransversal (C : Set M) : Prop where
  /-- Two weights of `C` are related only by translations. -/
  eq_one : ∀ {w : P.weylGroup} {x y : M}, x ∈ C → y ∈ C → latticeDotAction P b w x - y ∈ T → w = 1
  /-- Two weights of `C` are not congruent modulo `T`. -/
  eq_of_sub_mem : ∀ {x y : M}, x ∈ C → y ∈ C → x - y ∈ T → x = y
  /-- Every weight is fixed by an element of sign `-1`, or lies in the orbit of a weight of `C`. -/
  exists_mem : ∀ x : M,
    (∃ w : P.weylGroup, weylSign P b w = -1 ∧ latticeDotAction P b w x - x ∈ T) ∨
    ∃ w : P.weylGroup, ∃ y ∈ C, latticeDotAction P b w x - y ∈ T

variable {P b T} {C : Set M}

namespace IsFreeDotTransversal

omit [Fintype P.weylGroup] in
/-- The classes of the weights of a transversal are distinct. -/
theorem injective_mk (hC : IsFreeDotTransversal P b T C) :
    Function.Injective fun ν : C ↦ ((ν : M) : M ⧸ T) := fun x y h ↦
  Subtype.ext (hC.eq_of_sub_mem x.property y.property (QuotientAddGroup.eq_iff_sub_mem.mp h))

/-- For `x` and `ν` in a transversal, the coefficient of `J_T(e^x)` at the class of `ν` is `1` if
`x = ν` and `0` otherwise. -/
theorem coeff_foldedAlternatization_single (hC : IsFreeDotTransversal P b T C) (x ν : C) :
    (foldedAlternatization P b T (single (x : M) 1)).coeff ((ν : M) : M ⧸ T) =
      Finsupp.single x (1 : ℤ) ν := by
  rw [foldedAlternatization_single, coeff_sum, sum_apply, Fintype.sum_eq_single 1 fun w hw ↦ ?_]
  · simp only [map_one, Units.val_one, one_smul, latticeDotAction_one, coeff_single]
    exact Finsupp.single_apply_left hC.injective_mk x ν 1
  · rw [coeff_smul_apply, coeff_single, Finsupp.single_eq_of_ne', smul_zero]
    exact fun h ↦ hw (hC.eq_one x.property ν.property (QuotientAddGroup.eq_iff_sub_mem.mp h))

/-- The folded alternatization of `f` vanishes when its coefficients at a transversal do. -/
theorem foldedAlternatization_eq_zero (hC : IsFreeDotTransversal P b T C)
    (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) {f : AddMonoidAlgebra ℤ M}
    (h : ∀ ν : C, (foldedAlternatization P b T f).coeff ((ν : M) : M ⧸ T) = 0) :
    foldedAlternatization P b T f = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have key {w : P.weylGroup} {y : M} (hy : latticeDotAction P b w x - y ∈ T) :
      (foldedAlternatization P b T f).coeff (y : M ⧸ T) =
        (weylSign P b w : ℤ) * (foldedAlternatization P b T f).coeff (x : M ⧸ T) := by
    rw [← coeff_foldedAlternatization_latticeDotAction P b T hT,
      QuotientAddGroup.eq_iff_sub_mem.mpr hy]
  rw [coeff_zero, zero_apply]
  obtain ⟨w, hw, hx⟩ | ⟨w, y, hyC, hy⟩ := hC.exists_mem x
  · have := key hx
    rw [hw, Units.val_neg, Units.val_one] at this
    omega
  · have := key hy
    rw [h ⟨y, hyC⟩, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (Units.ne_zero _)

end IsFreeDotTransversal

variable (P b T C) in
/-- The coefficients of the folded alternatization of a Weyl-invariant element at a transversal. -/
private def foldedCoeff (hC : IsFreeDotTransversal P b T C) :
    FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup →ₗ[ℤ] C →₀ ℤ :=
  Finsupp.lcomapDomain _ hC.injective_mk ∘ₗ (coeffLinearEquiv ℤ).toLinearMap ∘ₗ
    foldedAlternatization P b T ∘ₗ
      (FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup).subtype.toIntAlgHom.toLinearMap

private theorem foldedCoeff_apply (hC : IsFreeDotTransversal P b T C)
    (f : FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup) (ν : C) :
    foldedCoeff P b T C hC f ν =
      (foldedAlternatization P b T (f : AddMonoidAlgebra ℤ M)).coeff ((ν : M) : M ⧸ T) := by
  simp [foldedCoeff]

private theorem foldedCoeff_weylCharacter (hC : IsFreeDotTransversal P b T C) (ν : C) :
    foldedCoeff P b T C hC ⟨weylCharacter P b ν, isWeylInvariant_weylCharacter P b ν⟩ =
      Finsupp.single ν 1 := by
  ext κ
  rw [foldedCoeff_apply, foldedAlternatization_weylCharacter, hC.coeff_foldedAlternatization_single]

private theorem surjective_foldedCoeff (hC : IsFreeDotTransversal P b T C) :
    Function.Surjective (foldedCoeff P b T C hC) := by
  refine fun c ↦ ⟨Finsupp.linearCombination ℤ (fun ν : C ↦
    ⟨weylCharacter P b ν, isWeylInvariant_weylCharacter P b ν⟩) c, ?_⟩
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  simp only [map_zsmul, foldedCoeff_weylCharacter, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.sum_single]

private theorem ker_foldedCoeff (hC : IsFreeDotTransversal P b T C)
    (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) :
    (fusionIdeal P b T).restrictScalars ℤ = LinearMap.ker (foldedCoeff P b T C hC) := by
  ext f
  rw [Submodule.restrictScalars_mem, mem_fusionIdeal_iff, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun h ↦ hC.foldedAlternatization_eq_zero hT fun ν ↦ ?_⟩
  · ext ν
    rw [foldedCoeff_apply, h]
    simp
  · rw [← foldedCoeff_apply hC, h, zero_apply]

/-- **The fusion ring has a basis of Weyl characters**, indexed by a transversal `C` of the free
orbits of the dot action of `W ⋉ T` (`RootPairing.IsFreeDotTransversal`). The coordinate at `ν` of
the class of `f` is the coefficient of the folded alternatization of `f` at `ν`
(`RootPairing.fusionBasis_repr_mk`), and the basis vector at `ν` is the class of the Weyl character
of `ν` (`RootPairing.fusionBasis_apply`). -/
def fusionBasis (hC : IsFreeDotTransversal P b T C) (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T) :
    Module.Basis C ℤ
      (FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup ⧸ fusionIdeal P b T) :=
  .ofRepr <| (Submodule.Quotient.restrictScalarsEquiv ℤ (fusionIdeal P b T)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_foldedCoeff hC hT) ≪≫ₗ
      (foldedCoeff P b T C hC).quotKerEquivOfSurjective (surjective_foldedCoeff hC)

variable (hC : IsFreeDotTransversal P b T C) (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T)

/-- The coordinates of the class of `f` in the fusion ring are the coefficients of `J_T(f)`. -/
@[simp]
theorem fusionBasis_repr_mk (f : FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup) (ν : C) :
    (fusionBasis hC hT).repr (Ideal.Quotient.mk _ f) ν =
      (foldedAlternatization P b T (f : AddMonoidAlgebra ℤ M)).coeff ((ν : M) : M ⧸ T) := by
  simp only [fusionBasis, ← Ideal.Quotient.mk_eq_mk, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, foldedCoeff_apply]

/-- The basis vector of the fusion ring at `ν` is the class of the Weyl character of `ν`. -/
theorem fusionBasis_apply (ν : C) :
    fusionBasis hC hT ν =
      Ideal.Quotient.mk _ ⟨weylCharacter P b ν, isWeylInvariant_weylCharacter P b ν⟩ := by
  refine (fusionBasis hC hT).repr.injective ?_
  ext κ
  rw [Module.Basis.repr_self, fusionBasis_repr_mk, foldedAlternatization_weylCharacter,
    hC.coeff_foldedAlternatization_single]

/-- **The structure constants of the fusion ring are the Kac–Walton numbers**: the coordinate at `ν`
of the product of the basis vectors at `λ` and `μ` is
`∑_w sgn(w) ∑_{t ∈ T} [e^{w ⬝ ν + t - λ}] χ(μ)`. -/
theorem fusionBasis_repr_mul (lam μ ν : C) :
    (fusionBasis hC hT).repr (fusionBasis hC hT lam * fusionBasis hC hT μ) ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
        ∑ᶠ t : T, (weylCharacter P b (μ : M)).coeff (latticeDotAction P b w ν + t - lam) := by
  rw [fusionBasis_apply, fusionBasis_apply, ← map_mul, fusionBasis_repr_mk, Subring.coe_mul,
    coeff_foldedAlternatization_weylCharacter_mul T hT (isWeylInvariant_weylCharacter P b _)]

open scoped Classical in
/-- **The structure constants of the fusion ring in terms of products of Weyl characters**: the
coordinate at `ν` of the product of the basis vectors at `λ` and `μ` is
`∑_w sgn(w) ∑_{t ∈ T} N(w ⬝ ν + t)`, the inner sum over the `t` with `w ⬝ ν + t` dominant. Here
`N(κ)` is the coefficient at `κ` of the dot alternatization of `χ(λ) χ(μ)`; for dominant `κ` it is
the coefficient of `χ(κ)` in `χ(λ) χ(μ)`, a tensor product multiplicity if `λ` and `μ` are
dominant. -/
theorem fusionBasis_repr_mul_eq_sum_dominant (lam μ ν : C) :
    (fusionBasis hC hT).repr (fusionBasis hC hT lam * fusionBasis hC hT μ) ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
        ∑ᶠ t : T, if latticeDotAction P b w ν + t ∈ dominantChamber P b then
          (dotAlternatization P b (weylCharacter P b (lam : M) * weylCharacter P b (μ : M))).coeff
            (latticeDotAction P b w ν + t) else 0 := by
  rw [fusionBasis_apply, fusionBasis_apply, ← map_mul, fusionBasis_repr_mk, Subring.coe_mul,
    coeff_foldedAlternatization_eq_sum_dominant T hT]

end RootPairing
