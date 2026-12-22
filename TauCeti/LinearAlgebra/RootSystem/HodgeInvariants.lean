/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
public import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange

/-!
# The Hodge invariants of a cocharacter

Let `P` be an integral root datum with cocharacter lattice `N` and base `b`, and let a group `Γ` act
on it by `μ : Γ →* P.Aut`, preserving `b`. The case of interest is the absolute Galois group of a
field acting on the based root datum of a reductive group `G`. The algebraic fundamental group of
`G` is `π₁ = N ⧸ ℤΦ^∨`, and a Weyl orbit in `N` is a geometric conjugacy class of cocharacters of
`G`. This file attaches to a cocharacter `x` its two **Hodge invariants**, which bound the
isocrystals with `G`-structure of type `{x}`:

* the integral invariant `x^♯`, the class of `x` in the coinvariants `(π₁)_Γ`, torsion included;
* the rational invariant `x^◇`, the average `|Γ x*|⁻¹ ∑_{y ∈ Γ x*} y` in `ℚ ⊗ N` of the
  `Γ`-orbit of the dominant representative `x*` of `x`.

Both depend only on the Weyl orbit of `x`. The rational invariant is dominant and fixed by `Γ`. The
two are related through `δ : ℚ ⊗ N → ℚ ⊗ π₁`: the image `δ (x^◇)` is the rational average of `x^♯`.
Rational averaging is an isomorphism `(ℚ ⊗ π₁)_Γ ≃ (ℚ ⊗ π₁)^Γ`
(`Representation.coinvariantsEquivInvariants`), but on the integral coinvariants it kills exactly
the torsion. So `x^♯` is not determined by `x^◇`: for the norm-one torus of a quadratic extension
and `x = 1`, the rational invariant vanishes and the integral one is the nonzero element of `ℤ/2`.

## Implementation notes

The dominance statements use the coweight side of the root system, that is, the flipped pairing
`P.flip` and base `b.flip`, whose weights are the cocharacters. Its reducedness is the assumption
`[P.flip.IsReduced]`; it follows from that of `P` (`RootPairing.flip_isReduced`).

The group `Γ` is a compact topological group whose action on cocharacters is smooth
(`Representation.IsSmooth`). This covers finite groups with the discrete topology, and Galois groups
acting through a finite quotient (`RootPairing.isSmooth_dualGaloisRepresentation_of_isOpen_ker`),
without choosing the quotient. The average is `Representation.smoothAverage`.

The action on `π₁`, and so the integral invariant, only depends on the action on the root datum up
to the Weyl group (`RootPairing.fundamentalGroupRepresentation_eq_of_forall_mul_inv_mem`). For the
rational invariant of a group that is not quasi-split, `μ` should be the action on the based root
datum, that is, the action for the quasi-split inner form.

## Main definitions

* `RootPairing.fundamentalGroupRepresentation μ`: the action of `Γ` on `N ⧸ ℤΦ^∨`.
* `RootPairing.hodgeSharp μ`: the integral invariant `x ↦ x^♯`, a linear map.
* `RootPairing.hodgeDiamond b μ`: the rational invariant `x ↦ x^◇`.

## Main results

* `RootPairing.ker_hodgeSharp`: `x^♯ = 0` exactly when `x` lies in `ℤΦ^∨` plus the span of the
  differences `σ y - y`.
* `RootPairing.hodgeSharp_weylGroup_smul`, `RootPairing.hodgeDiamond_weylGroup_smul`: both
  invariants depend only on the Weyl orbit.
* `RootPairing.hodgeDiamond_eq_finsum_orbit`, `RootPairing.hodgeDiamond_eq_finsum_quotient`: the
  rational invariant as an average over an orbit, and over the cosets of an open subgroup, with the
  index as the explicit normalization.
* `RootPairing.hodgeDiamond_mem_invariants`, `RootPairing.hodgeDiamond_mem_dominantChamber`: the
  rational invariant is fixed by `Γ` and dominant.
* `RootPairing.baseChange_mkQ_hodgeDiamond`: `δ (x^◇)` is the average of `x^♯`, and
  `RootPairing.isOfFinAddOrder_hodgeSharp_iff`: `x^♯` is torsion exactly when `δ (x^◇) = 0`.
* `RootPairing.lift_hodgeSharp_comp`, `RootPairing.smoothAverage_hodgeDiamond_comp_subtype`: the
  behaviour of the two invariants under restriction of `Γ`.
* `RootPairing.hodgeDiamond_neg`: `(-x)^◇ = -w₀ (x^◇)`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math. J.
  171 (2022), §1.1.5.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1, for the algebraic fundamental group and its Galois action.
-/

public section

open MulAction Representation TauCeti TensorProduct

namespace RootPairing

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-! ### The action on the algebraic fundamental group -/

section Monoid

variable [Monoid Γ] (μ : Γ →* P.Aut)

/-- **The action on the algebraic fundamental group** `N ⧸ ℤΦ^∨` of a root datum induced by an
action `μ` on the root datum. -/
noncomputable def fundamentalGroupRepresentation : Representation ℤ Γ (N ⧸ P.corootSpan ℤ) :=
  (P.corootSubrepresentation (dualGaloisRepresentation μ)
    (mapsTo_dualGaloisRepresentation_range_coroot μ)).quotient

/-- An element of `Γ` acts on the class of a cocharacter through any representative. -/
@[simp]
theorem fundamentalGroupRepresentation_mk (σ : Γ) (x : N) :
    fundamentalGroupRepresentation μ σ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (dualGaloisRepresentation μ σ x) :=
  (rfl)

/-- The action on the algebraic fundamental group of an action restricted along `f` is the
restricted action. -/
@[simp]
theorem fundamentalGroupRepresentation_comp {Γ' : Type*} [Monoid Γ'] (f : Γ' →* Γ) :
    fundamentalGroupRepresentation (μ.comp f) = (fundamentalGroupRepresentation μ).comp f :=
  MonoidHom.ext fun σ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, MonoidHom.comp_apply,
      fundamentalGroupRepresentation_mk, dualGaloisRepresentation_comp]

/-- The projection from cocharacters to the algebraic fundamental group, as an intertwining map. -/
noncomputable def fundamentalGroupMk :
    (dualGaloisRepresentation μ).IntertwiningMap (fundamentalGroupRepresentation μ) :=
  (P.corootSubrepresentation (dualGaloisRepresentation μ)
    (mapsTo_dualGaloisRepresentation_range_coroot μ)).mkQ

/-- The projection to the algebraic fundamental group is the quotient map on underlying
modules. -/
@[simp]
theorem toLinearMap_fundamentalGroupMk :
    (fundamentalGroupMk μ).toLinearMap = (P.corootSpan ℤ).mkQ :=
  Subrepresentation.toLinearMap_mkQ _

/-- The projection to the algebraic fundamental group sends a cocharacter to its class. -/
@[simp]
theorem fundamentalGroupMk_apply (x : N) :
    fundamentalGroupMk μ x = Submodule.Quotient.mk x :=
  congr($(toLinearMap_fundamentalGroupMk μ) x)

/-- The projection to the algebraic fundamental group is surjective. -/
theorem fundamentalGroupMk_surjective : Function.Surjective (fundamentalGroupMk μ) :=
  Subrepresentation.mkQ_surjective _

/-- **The Weyl group acts trivially on the algebraic fundamental group.** -/
@[simp]
theorem mk_corootSpan_weylGroup_smul (w : P.flip.weylGroup) (x : N) :
    (Submodule.Quotient.mk (w • x) : N ⧸ P.corootSpan ℤ) = Submodule.Quotient.mk x :=
  -- The coroot span of `P` is the root span of `P.flip` by definition.
  (Submodule.Quotient.eq _).mpr (weylGroup.smul_sub_mem_rootSpan w x)

/-- **Inner twisting does not change the action on the algebraic fundamental group**: two actions
which differ by Weyl-group elements, such as the Galois actions on the root datum of a reductive
group and of its quasi-split inner form, induce the same representation. -/
theorem fundamentalGroupRepresentation_eq_of_forall_mul_inv_mem {μ ν : Γ →* P.Aut}
    (h : ∀ σ, μ σ * (ν σ)⁻¹ ∈ P.weylGroup) :
    fundamentalGroupRepresentation μ = fundamentalGroupRepresentation ν := by
  refine MonoidHom.ext fun σ ↦ Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_)
  have hσ : dualGaloisAction μ σ =
      (weylGroupFlipEquiv P ⟨_, h σ⟩ : P.flip.Aut) * dualGaloisAction ν σ := by
    rw [coe_weylGroupFlipEquiv_apply, dualGaloisAction_apply, dualGaloisAction_apply, ← map_mul,
      inv_mul_cancel_right]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, fundamentalGroupRepresentation_mk]
  rw [dualGaloisRepresentation_apply, hσ, mul_smul, ← Subgroup.smul_def,
    mk_corootSpan_weylGroup_smul, dualGaloisRepresentation_apply]

section Smooth

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] (μ : Γ →* P.Aut)

/-- An action with open kernel, such as a Galois action trivialized by a finite extension, is
smooth on cocharacters. -/
theorem isSmooth_dualGaloisRepresentation_of_isOpen_ker (h : IsOpen (μ.ker : Set Γ)) :
    IsSmooth (dualGaloisRepresentation μ) where
  isOpen_stabilizer x := Subgroup.isOpen_mono (fun σ hσ ↦ by
    rw [mem_stabilizer, dualGaloisRepresentation_apply, dualGaloisAction_apply,
      (MonoidHom.mem_ker).mp hσ, map_one, one_smul]) h

/-- The trivial action is smooth on cocharacters. -/
instance isSmooth_dualGaloisRepresentation_one :
    IsSmooth (dualGaloisRepresentation (1 : Γ →* P.Aut)) :=
  isSmooth_dualGaloisRepresentation_of_isOpen_ker _ (by simp)

/-- The restriction to a subgroup of an action smooth on cocharacters is smooth on
cocharacters. -/
instance isSmooth_dualGaloisRepresentation_comp_subtype [IsSmooth (dualGaloisRepresentation μ)]
    (H : Subgroup Γ) : IsSmooth (dualGaloisRepresentation (μ.comp H.subtype)) := by
  rw [dualGaloisRepresentation_comp]
  infer_instance

/-- The action on the algebraic fundamental group is smooth when that on cocharacters is. -/
instance isSmooth_fundamentalGroupRepresentation [IsSmooth (dualGaloisRepresentation μ)] :
    IsSmooth (fundamentalGroupRepresentation μ) :=
  IsSmooth.of_surjective (fundamentalGroupMk μ) (fundamentalGroupMk_surjective μ)

end Smooth

end Monoid

/-! ### The integral invariant `μ^♯` -/

section Sharp

variable [Monoid Γ] (μ : Γ →* P.Aut)

/-- **The integral Hodge invariant** `x^♯` of a cocharacter `x`: its class in the coinvariants
`π₁_Γ` of the algebraic fundamental group `π₁ = N ⧸ ℤΦ^∨`. Torsion is retained. It depends only on
the Weyl orbit of `x`, so it is the class of the dominant representative
(`RootPairing.hodgeSharp_dominantRepresentative`). -/
noncomputable def hodgeSharp : N →ₗ[ℤ] Coinvariants (fundamentalGroupRepresentation μ) :=
  Coinvariants.mk _ ∘ₗ (P.corootSpan ℤ).mkQ

/-- The integral Hodge invariant is the coinvariant class of the class modulo coroots. -/
theorem hodgeSharp_apply (x : N) :
    hodgeSharp μ x =
      Coinvariants.mk (fundamentalGroupRepresentation μ) (Submodule.Quotient.mk x) :=
  (rfl)

/-- Every coinvariant class of the algebraic fundamental group is `x^♯` for a cocharacter `x`. -/
theorem hodgeSharp_surjective : Function.Surjective (hodgeSharp μ) :=
  (Coinvariants.mk_surjective _).comp (Submodule.mkQ_surjective _)

/-- The integral Hodge invariant is unchanged under the Weyl group. -/
@[simp]
theorem hodgeSharp_weylGroup_smul (w : P.flip.weylGroup) (x : N) :
    hodgeSharp μ (w • x) = hodgeSharp μ x := by
  rw [hodgeSharp_apply, mk_corootSpan_weylGroup_smul, hodgeSharp_apply]

/-- The integral Hodge invariant is unchanged under the action of `Γ`. -/
theorem hodgeSharp_dualGaloisRepresentation (σ : Γ) (x : N) :
    hodgeSharp μ (dualGaloisRepresentation μ σ x) = hodgeSharp μ x := by
  rw [hodgeSharp_apply, ← fundamentalGroupRepresentation_mk, Coinvariants.mk_self_apply,
    hodgeSharp_apply]

/-- **The fibres of the integral Hodge invariant**: `x^♯ = 0` exactly when `x` is the sum of an
element of the coroot lattice and of differences `σ y - y`. -/
theorem ker_hodgeSharp :
    LinearMap.ker (hodgeSharp μ) =
      P.corootSpan ℤ ⊔ Coinvariants.ker (dualGaloisRepresentation μ) := by
  have h := (fundamentalGroupMk μ).map_coinvariantsKer_of_surjective
    (fundamentalGroupMk_surjective μ)
  have hker : LinearMap.ker (hodgeSharp μ) =
      (Coinvariants.ker (fundamentalGroupRepresentation μ)).comap (P.corootSpan ℤ).mkQ :=
    Submodule.ext fun _ ↦ Coinvariants.mk_eq_zero _
  rw [hker, ← h, toLinearMap_fundamentalGroupMk, Submodule.comap_map_eq, Submodule.ker_mkQ,
    sup_comm]

/-- **Restricting the action**: the integral Hodge invariant for `Γ` is the image of the one for a
subgroup, or more generally for a group mapping to `Γ`, in the smaller coinvariants. -/
theorem lift_hodgeSharp_comp {Γ' : Type*} [Monoid Γ'] (f : Γ' →* Γ) (x : N) :
    Coinvariants.lift (fundamentalGroupRepresentation (μ.comp f))
      (Coinvariants.mk (fundamentalGroupRepresentation μ))
      (fun σ ↦ LinearMap.ext fun y ↦ by
        rw [fundamentalGroupRepresentation_comp, LinearMap.comp_apply, MonoidHom.comp_apply,
          Coinvariants.mk_self_apply]) (hodgeSharp (μ.comp f) x) =
      hodgeSharp μ x :=
  (rfl)

/-- The integral Hodge invariant of `x` is the class of the dominant representative of its Weyl
orbit. -/
@[simp]
theorem hodgeSharp_dominantRepresentative [Finite ι] [P.flip.IsReduced] (b : P.Base) (x : N) :
    hodgeSharp μ (P.flip.dominantRepresentative b.flip x) = hodgeSharp μ x := by
  obtain ⟨w, hw⟩ := P.flip.exists_weylGroup_smul_eq_dominantRepresentative b.flip x
  rw [← hw, hodgeSharp_weylGroup_smul]

end Sharp

/-! ### The rational invariant `μ^◇` -/

section Diamond

variable [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  [Finite ι] [P.flip.IsReduced] (b : P.Base) (μ : Γ →* P.Aut)
  [IsSmooth (dualGaloisRepresentation μ)]

/-- **The rational Hodge invariant** `x^◇` of a cocharacter `x`: the average in `ℚ ⊗ N` of the
`Γ`-orbit of the dominant representative of `x`. The orbit is finite, since the action is smooth and
`Γ` is compact. -/
noncomputable def hodgeDiamond (x : N) : ℚ ⊗[ℤ] N :=
  ((dualGaloisRepresentation μ).baseChange ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ)
    (1 ⊗ₜ P.flip.dominantRepresentative b.flip x)

/-- The rational Hodge invariant of a dominant cocharacter is the average of its orbit. -/
theorem hodgeDiamond_of_mem_dominantChamber {x : N} (hx : x ∈ dominantChamber P.flip b.flip) :
    hodgeDiamond b μ x = ((dualGaloisRepresentation μ).baseChange ℚ).smoothAverage
      (hasUnitProOrder_of_algebra ℚ) (1 ⊗ₜ x) := by
  rw [hodgeDiamond, dominantRepresentative_eq_self_iff.mpr hx]

/-- The rational Hodge invariant is that of the dominant representative. -/
@[simp]
theorem hodgeDiamond_dominantRepresentative (x : N) :
    hodgeDiamond b μ (P.flip.dominantRepresentative b.flip x) = hodgeDiamond b μ x := by
  rw [hodgeDiamond, dominantRepresentative_dominantRepresentative, hodgeDiamond]

/-- **The orbit average.** The rational Hodge invariant is `|Γ x*|⁻¹ ∑_{y ∈ Γ x*} y` for the
dominant representative `x*` of `x`. -/
theorem hodgeDiamond_eq_finsum_orbit (x : N) :
    hodgeDiamond b μ x =
      (Nat.card (Set.range fun σ : Γ ↦
        dualGaloisRepresentation μ σ (P.flip.dominantRepresentative b.flip x)) : ℚ)⁻¹ •
        ∑ᶠ y ∈ Set.range fun σ : Γ ↦
          dualGaloisRepresentation μ σ (P.flip.dominantRepresentative b.flip x),
          (1 : ℚ) ⊗ₜ[ℤ] y := by
  have hinj := P.flip.tensorProduct_mk_injective ℚ
  have hrange : (Set.range fun σ : Γ ↦ (dualGaloisRepresentation μ).baseChange ℚ σ
      ((1 : ℚ) ⊗ₜ[ℤ] P.flip.dominantRepresentative b.flip x)) =
      TensorProduct.mk ℤ ℚ N 1 '' Set.range fun σ : Γ ↦
        dualGaloisRepresentation μ σ (P.flip.dominantRepresentative b.flip x) := by
    rw [← Set.range_comp]
    simp [Function.comp_def]
  rw [hodgeDiamond, smoothAverage_apply, hrange, Nat.card_image_of_injective hinj,
    finsum_mem_image hinj.injOn, Ring.inverse_eq_inv']
  simp only [TensorProduct.mk_apply]

/-- **The average over a finite quotient.** For an open subgroup `H` fixing the dominant
representative `x*` of `x`, such as the Galois group of a splitting field, the rational Hodge
invariant is `[Γ : H]⁻¹ ∑_{q ∈ Γ ⧸ H} q x*`. -/
theorem hodgeDiamond_eq_finsum_quotient (x : N) {H : Subgroup Γ} (hH : IsOpen (H : Set Γ))
    (hx : H ≤ (dualGaloisRepresentation μ).stabilizer (P.flip.dominantRepresentative b.flip x)) :
    hodgeDiamond b μ x = (H.index : ℚ)⁻¹ • ∑ᶠ q : Γ ⧸ H, (1 : ℚ) ⊗ₜ[ℤ]
      dualGaloisRepresentation μ q.out (P.flip.dominantRepresentative b.flip x) := by
  rw [hodgeDiamond, smoothAverage_apply_of_le _ _ hH
    (hx.trans (stabilizer_le_stabilizer_baseChange_tmul _ _)), Ring.inverse_eq_inv']
  simp only [baseChange_apply, LinearMap.baseChange_tmul]

/-- The rational Hodge invariant depends only on the Weyl orbit. -/
@[simp]
theorem hodgeDiamond_weylGroup_smul (w : P.flip.weylGroup) (x : N) :
    hodgeDiamond b μ (w • x) = hodgeDiamond b μ x := by
  rw [hodgeDiamond, dominantRepresentative_weylGroup_smul, hodgeDiamond]

/-- The rational Hodge invariant of the zero cocharacter is zero. -/
@[simp]
theorem hodgeDiamond_zero : hodgeDiamond b μ 0 = 0 := by
  rw [hodgeDiamond, dominantRepresentative_zero, tmul_zero, map_zero]

/-- The rational Hodge invariant is additive on dominant cocharacters. -/
theorem hodgeDiamond_add {x y : N} (hx : x ∈ dominantChamber P.flip b.flip)
    (hy : y ∈ dominantChamber P.flip b.flip) :
    hodgeDiamond b μ (x + y) = hodgeDiamond b μ x + hodgeDiamond b μ y := by
  rw [hodgeDiamond_of_mem_dominantChamber b μ hx, hodgeDiamond_of_mem_dominantChamber b μ hy,
    hodgeDiamond_of_mem_dominantChamber b μ (add_mem_dominantChamber _ _ hx hy), tmul_add, map_add]

/-- The rational Hodge invariant commutes with natural multiples. -/
@[simp]
theorem hodgeDiamond_nsmul (n : ℕ) (x : N) :
    hodgeDiamond b μ (n • x) = n • hodgeDiamond b μ x := by
  rw [hodgeDiamond, hodgeDiamond, ← natCast_zsmul,
    dominantRepresentative_smul_of_nonneg _ _ (Nat.cast_nonneg n), natCast_zsmul,
    ← TensorProduct.mk_apply, map_nsmul, map_nsmul, TensorProduct.mk_apply]

/-- **The rational Hodge invariant is fixed by `Γ`.** -/
theorem hodgeDiamond_mem_invariants (x : N) :
    hodgeDiamond b μ x ∈ ((dualGaloisRepresentation μ).baseChange ℚ).invariants :=
  smoothAverage_apply_mem_invariants _ _ _

/-- If the dominant representative is fixed by `Γ`, it is the rational Hodge invariant. -/
theorem hodgeDiamond_of_dominantRepresentative_mem_invariants {x : N}
    (hx : P.flip.dominantRepresentative b.flip x ∈ (dualGaloisRepresentation μ).invariants) :
    hodgeDiamond b μ x = 1 ⊗ₜ P.flip.dominantRepresentative b.flip x :=
  smoothAverage_apply_of_mem_invariants _ _ fun σ ↦ by
    rw [baseChange_apply, LinearMap.baseChange_tmul, hx σ]

/-- If the action is trivial, as for a split group, the rational Hodge invariant is the dominant
representative. -/
@[simp]
theorem hodgeDiamond_one (x : N) :
    hodgeDiamond b (1 : Γ →* P.Aut) x = 1 ⊗ₜ P.flip.dominantRepresentative b.flip x :=
  hodgeDiamond_of_dominantRepresentative_mem_invariants b 1 fun σ ↦ by
    rw [dualGaloisRepresentation_apply, dualGaloisAction_one, one_apply, one_smul]

/-- **Compatibility of the two invariants**: the image of `x^◇` in `ℚ ⊗ π₁` is the average of
`x^♯ ⊗ 1`. -/
theorem baseChange_mkQ_hodgeDiamond (x : N) :
    (P.corootSpan ℤ).mkQ.baseChange ℚ (hodgeDiamond b μ x) =
      (fundamentalGroupRepresentation μ).coinvariantsAverage
        (hasUnitProOrder_of_algebra ℚ) (hodgeSharp μ x) := by
  rw [← hodgeSharp_dominantRepresentative μ b, hodgeSharp_apply, coinvariantsAverage_mk,
    hodgeDiamond, ← toLinearMap_fundamentalGroupMk μ]
  simpa only [← IntertwiningMap.toLinearMap_baseChange, IntertwiningMap.coe_toLinearMap,
    IntertwiningMap.baseChange_tmul, fundamentalGroupMk_apply]
    using IntertwiningMap.map_smoothAverage _ (hasUnitProOrder_of_algebra ℚ)
      ((fundamentalGroupMk μ).baseChange ℚ) (1 ⊗ₜ P.flip.dominantRepresentative b.flip x)

/-- **What the rational invariant forgets**: the integral invariant `x^♯` is torsion exactly when
`x^◇` vanishes in `ℚ ⊗ π₁`. -/
theorem isOfFinAddOrder_hodgeSharp_iff (x : N) :
    IsOfFinAddOrder (hodgeSharp μ x) ↔
      (P.corootSpan ℤ).mkQ.baseChange ℚ (hodgeDiamond b μ x) = 0 := by
  rw [baseChange_mkQ_hodgeDiamond, coinvariantsAverage_eq_zero_iff]

/-- **Restricting the action**: averaging the rational Hodge invariant for a compact subgroup `Γ'`
over `Γ` gives the rational Hodge invariant for `Γ`. -/
theorem smoothAverage_hodgeDiamond_comp_subtype (Γ' : Subgroup Γ) [CompactSpace Γ']
    (x : N) :
    ((dualGaloisRepresentation μ).baseChange ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ)
      (hodgeDiamond b (μ.comp Γ'.subtype) x) = hodgeDiamond b μ x := by
  simp only [hodgeDiamond, dualGaloisRepresentation_comp, baseChange_comp]
  exact smoothAverage_smoothAverage_subgroup _ _ Γ' (hasUnitProOrder_of_algebra ℚ) _

section Based

variable {μ} (hμ : ∀ σ, μ σ ∈ b.basedAut)
include hμ

/-- For an action preserving the base, the rational Hodge invariant is unchanged under the action
of `Γ`. -/
theorem hodgeDiamond_dualGaloisRepresentation (σ : Γ) (x : N) :
    hodgeDiamond b μ (dualGaloisRepresentation μ σ x) = hodgeDiamond b μ x := by
  rw [hodgeDiamond, dualGaloisRepresentation_apply, dominantRepresentative_smul_of_mem_basedAut _ _
    (dualGaloisAction_preserves_dualBase hμ σ), ← dualGaloisRepresentation_apply,
    ← LinearMap.baseChange_tmul, ← baseChange_apply, smoothAverage_apply_apply, hodgeDiamond]

/-- **The rational Hodge invariant is dominant** for an action preserving the base. -/
theorem hodgeDiamond_mem_dominantChamber [Module.Free ℤ M] [Module.Finite ℤ M] (x : N) :
    hodgeDiamond b μ x ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) := by
  refine (convex_dominantChamber _ _).smoothAverage_mem _ fun σ ↦ ?_
  rw [baseChange_apply, LinearMap.baseChange_tmul,
    tmul_mem_dominantChamber_baseChange_iff _ _ one_pos, dualGaloisRepresentation_apply,
    ← dominantRepresentative_smul_of_mem_basedAut _ _ (dualGaloisAction_preserves_dualBase hμ σ)]
  exact dominantRepresentative_mem_dominantChamber _ _ _

/-- **The rational Hodge invariant of the inverse cocharacter**: `(-x)^◇ = -w₀ x^◇`. -/
theorem hodgeDiamond_neg (x : N) :
    hodgeDiamond b μ (-x) =
      (DistribSMul.toLinearMap ℤ N (oppositionAut P.flip b.flip)).baseChange ℚ
        (hodgeDiamond b μ x) := by
  have hcomm (σ : Γ) : Commute
      ((DistribSMul.toLinearMap ℤ N (oppositionAut P.flip b.flip)).baseChange ℚ)
      ((dualGaloisRepresentation μ).baseChange ℚ σ) := by
    have h := commute_oppositionAut_of_mem_basedAut (dualGaloisAction_preserves_dualBase hμ σ)
    rw [baseChange_apply, commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1
    ext y
    simp only [LinearMap.comp_apply, DistribSMul.toLinearMap_apply, dualGaloisRepresentation_apply,
      ← mul_smul, h.eq]
  have h := congr($((commute_smoothAverage _ (hasUnitProOrder_of_algebra ℚ) hcomm).eq)
    (1 ⊗ₜ P.flip.dominantRepresentative b.flip x))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.baseChange_tmul,
    DistribSMul.toLinearMap_apply, ← dominantRepresentative_neg] at h
  exact h.symm

end Based

end Diamond

end RootPairing
