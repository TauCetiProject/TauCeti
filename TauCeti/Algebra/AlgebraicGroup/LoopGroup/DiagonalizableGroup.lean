/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Negative
public import TauCeti.RingTheory.LaurentSeries.Units

/-!
# The loop group of a diagonalizable group

Let `D(M)` be the diagonalizable group with character group `M`, and let `R` be an integral domain.
A loop `g` in `D(M)(R⸨t⸩)` gives a Laurent unit `g(m)` for each character `m`. The order of this
unit is additive in `m`, so it defines a cocharacter `M →* ℤ`, the order of the loop.

The loops of order zero are the positive loops; this holds for each commutative semiring `R` without
zero divisors. Each cocharacter is the order of a loop. Hence `LD(M)(R) / L⁺D(M)(R)` is the group of
cocharacters of `D(M)`. This is the Cartan decomposition for `D(M)`: the group is commutative, so
the double cosets of the positive loops are the cosets. A split torus of rank `n` is the case
`M = ℤⁿ`. No finiteness or freeness condition on `M` is necessary.

Some condition on `R` is necessary: over a nonreduced ring existence fails. For a nonzero nilpotent
`ε`, the loop `1 + ε t⁻¹` of `𝔾ₘ` is not a power of `t` times a positive loop
(`TauCeti.MultiplicativeGroup.not_exists_eq_single_mul_ofPowerSeries`).

Over an arbitrary commutative `k`-algebra `R`, possibly with nilpotent elements and a disconnected
spectrum, two things change. The exponents become a homomorphism `l` from `M` to the locally constant
functions `Spec R → ℤ`. It gives a loop `tˡ`, which over the clopen subsets of `Spec R` on which
`l m` is constant sends `m` to a power of `t`. Also, there are strictly negative loops, such as
`1 + ε t⁻¹`. Every loop is uniquely the product of a loop `tˡ`, a strictly negative loop and a
positive loop. A loop is a character `M →* R⸨t⸩ˣ`, and this follows from the direct product
decomposition `TauCeti.LaurentSeries.unitsMulEquiv` of `R⸨t⸩ˣ`: the components of a character are
characters. If `R` is reduced, the only strictly negative loop is the identity. These statements
hold for every group `M`, with `D(M)(A)` read as the group of characters `M →* Aˣ`; these are the
points of the diagonalizable group of the abelianization of `M`.

## Main definitions

* `TauCeti.DiagonalizableGroup.loopOrder`: the order of a loop, as a homomorphism to cocharacters.
* `TauCeti.DiagonalizableGroup.loopQuotientEquiv`: loops modulo positive loops are the cocharacters.
* `TauCeti.DiagonalizableGroup.locallyConstantLoopPoint k M R`: the homomorphism `l ↦ tˡ`.
* `TauCeti.DiagonalizableGroup.loopFactorizationEquiv k M R`: the decomposition of the group of
  loops over an arbitrary ring as a direct product.

## Main results

* `TauCeti.DiagonalizableGroup.ker_loopOrder_eq_range_positiveLoopToLoop`: the loops of order zero
  are the positive loops.
* `TauCeti.DiagonalizableGroup.loopOrder_loopPoint`: the order of the loop `t^ψ` is `ψ`, so each
  cocharacter is the order of a loop.
* `TauCeti.DiagonalizableGroup.exists_eq_loopPoint_mul`: each loop is `t^ψ g` for a cocharacter `ψ`
  and a positive loop `g`. The pair is unique by
  `TauCeti.DiagonalizableGroup.loopPoint_mul_eq_loopPoint_mul_iff`.
* `TauCeti.DiagonalizableGroup.mem_negativeLoopSubgroup_iff`: a loop is strictly negative exactly
  when its values at the characters lie in `TauCeti.LaurentSeries.negativeUnits R`.
* `TauCeti.DiagonalizableGroup.negativeLoopSubgroup_eq_bot`: over a reduced ring the only strictly
  negative loop is the identity.
* `TauCeti.DiagonalizableGroup.pointsMulEquiv_loopFactorizationEquiv`: on values at characters, the
  decomposition of loops is that of units.
* `TauCeti.DiagonalizableGroup.mapValue_locallyConstantLoopPoint` and
  `TauCeti.DiagonalizableGroup.mapValue_loopFactorizationEquiv`: naturality in `R`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Chapter VI.1.
-/

public section

open CategoryTheory WithConv PowerSeries LaurentSeries TauCeti.HopfAlgebra TauCeti.Cocharacter

universe u v w w'

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace DiagonalizableGroup

section Order

variable (k : Type u) [CommSemiring k] (M : Type v) [CommGroup M]
variable (R : Type w) [CommSemiring R] [NoZeroDivisors R] [Algebra k R]

/-- The **order of a loop** in the diagonalizable group with character group `M`: the cocharacter
which sends a character `m` to the order of the Laurent series `g(m)`. -/
noncomputable def loopOrder :
    WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩) →* (M →* Multiplicative ℤ) :=
  (pointsMulEquiv (R := k)).toMonoidHom.compr₂ (LaurentSeries.unitOrderHom R)

variable {k M R}

/-- The value of the order of a loop at a character is the order of a Laurent series. -/
@[simp]
theorem loopOrder_apply (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) (m : M) :
    loopOrder k M R g m =
      Multiplicative.ofAdd (pointsMulEquiv (R := k) g m : R⸨X⸩).order :=
  LaurentSeries.unitOrderHom_apply _

/-- A loop has order zero exactly when it extends to the formal disc. -/
theorem ker_loopOrder :
    (loopOrder k M R).ker =
      (AlgHom.mapValue (H := MonoidAlgebra k M)
        (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)).range := by
  ext g
  rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    mem_mrange_mapValue_iff_forall_pointsMulEquiv HahnSeries.ofPowerSeries_injective,
    MonoidHom.mem_ker, MonoidHom.ext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [loopOrder_apply, ← LaurentSeries.unitOrderHom_apply, one_apply, ← MonoidHom.mem_ker,
    LaurentSeries.ker_unitOrderHom, MonoidHom.mem_range]
  exact exists_congr fun a ↦ by
    rw [Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass, HahnSeries.coe_ofPowerSeriesAlg]

end Order

section Domain

variable {k : Type u} {M : Type v} [CommGroup M]

section Points

variable {R : Type w} [CommRing R] [IsDomain R]

variable [CommRing k] [Algebra k R]

/-- The order of the loop `t^ψ` of a cocharacter `ψ` is `ψ`. -/
@[simp]
theorem loopOrder_loopPoint (ψ : M →* Multiplicative ℤ) :
    loopOrder k M R (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) = ψ := by
  ext1 m
  rw [loopOrder_apply, ← LaurentSeries.unitOrderHom_apply, pointsMulEquiv_loopPoint,
    LaurentSeries.unitOrderHom_unitX_zpow, pairing_def, ofAdd_toAdd]

/-- Each cocharacter is the order of a loop. -/
theorem loopOrder_surjective : Function.Surjective (loopOrder k M R) :=
  fun ψ ↦ ⟨_, loopOrder_loopPoint ψ⟩

/-- **Loops of a diagonalizable group over a domain.** Every loop is `t^ψ g` for a cocharacter `ψ`
and a positive loop `g`. -/
theorem exists_eq_loopPoint_mul (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) :
    ∃ (ψ : M →* Multiplicative ℤ) (p : WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)),
      g = loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p := by
  have h : (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter (loopOrder k M R g)))⁻¹ *
      g ∈ (loopOrder k M R).ker := by
    rw [← MonoidHom.eq_iff, loopOrder_loopPoint]
  rw [ker_loopOrder] at h
  obtain ⟨p, hp⟩ := h
  exact ⟨_, p, by rw [hp, mul_inv_cancel_left]⟩

end Points

variable (k M) [CommRing k] (R : CommAlgCat.{w} k)

/-- A loop has order zero exactly when it is a positive loop. -/
theorem ker_loopOrder_eq_range_positiveLoopToLoop [NoZeroDivisors R] :
    (loopOrder k M R).ker =
      ((positiveLoopToLoop k (MonoidAlgebra k M)).app R).hom.range := by
  rw [ker_loopOrder, positiveLoopToLoop_app_hom]
  -- The two sides differ only in the bundling of the coefficient algebra `R`.
  rfl

variable [IsDomain R]

/-- **The Cartan decomposition for diagonalizable groups.** Over an integral domain, the loops
modulo the positive loops are the cocharacters. -/
noncomputable def loopQuotientEquiv :
    (loopGroup k (MonoidAlgebra k M)).obj R ⧸
        ((positiveLoopToLoop k (MonoidAlgebra k M)).app R).hom.range ≃*
      (M →* Multiplicative ℤ) :=
  QuotientGroup.liftEquiv _ (loopOrder_surjective (k := k) (M := M) (R := R))
    (ker_loopOrder_eq_range_positiveLoopToLoop k M R).symm

/-- The bijection sends the class of a loop to its order. -/
-- Not `@[simp]`: `Functor.comp_obj` already rewrites the type of the left-hand side.
theorem loopQuotientEquiv_mk (g : (loopGroup k (MonoidAlgebra k M)).obj R) :
    loopQuotientEquiv k M R (QuotientGroup.mk g) = loopOrder k M R g :=
  QuotientGroup.liftEquiv_mk _ _ _ g

/-- The inverse of the bijection sends a cocharacter `ψ` to the class of the loop `t^ψ`. -/
-- Not `@[simp]`: `Functor.comp_obj` already rewrites the type of the left-hand side.
theorem loopQuotientEquiv_symm_apply (ψ : M →* Multiplicative ℤ) :
    (loopQuotientEquiv k M R).symm ψ =
      QuotientGroup.mk (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) :=
  (MulEquiv.symm_apply_eq _).mpr
    ((loopQuotientEquiv_mk k M R _).trans (loopOrder_loopPoint ψ)).symm

end Domain

/-! ### Loops over an arbitrary ring -/

section Factorization

open TauCeti.LaurentSeries

variable {k : Type u} {M : Type v} [Group M] {R : Type w} [CommRing R]

section CommSemiring

variable [CommSemiring k] [Algebra k R]

variable (k M R) in
/-- **The loops `tˡ`**, for homomorphisms `l` from `M` to the locally constant functions
`Spec R → ℤ`. As a character `M →* R⸨t⸩ˣ`, the loop `tˡ` sends `m` to the locally constant power
`t ^ l m` of `t`. -/
noncomputable def locallyConstantLoopPoint :
    (M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) →*
      WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩) :=
  (pointsMulEquiv (R := k)).symm.toMonoidHom.comp (MonoidHom.compHom (unitXPow R))

/-- The value of `tˡ` at a character `m` is `t ^ l m`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_locallyConstantLoopPoint
    (l : M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) (m : M) :
    pointsMulEquiv (locallyConstantLoopPoint k M R l) m = unitXPow R (l m) := by
  rw [locallyConstantLoopPoint, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply, MonoidHom.compHom_apply_apply,
    MonoidHom.comp_apply]

/-- **`tˡ` is natural in `R`.** Applying an algebra map `f : R →ₐ[k] S` to the coefficients of `tˡ`
gives the loop over `S` whose exponent at `m` is `l m` composed with `Spec f`. -/
theorem mapValue_locallyConstantLoopPoint {S : Type w'} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (l : M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) (locallyConstantLoopPoint k M R l) =
      locallyConstantLoopPoint k M S ((LocallyConstant.comapAddMonoidHom
        ⟨PrimeSpectrum.comap (f : R →+* S), PrimeSpectrum.continuous_comap _⟩).toMultiplicative.comp
          l) := by
  refine pointsMulEquiv.injective (MonoidHom.ext fun m ↦ ?_)
  have h (u : R⸨X⸩ˣ) : Units.map (HahnSeries.mapAlgHom f).toMonoidHom u =
      Units.map ((HahnSeries.mapRingHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩) u :=
    Units.ext (by simp)
  rw [pointsMulEquiv_mapValue, MonoidHom.comp_apply, pointsMulEquiv_locallyConstantLoopPoint,
    pointsMulEquiv_locallyConstantLoopPoint, h, map_unitXPow]
  simp

end CommSemiring

variable [CommRing k] [Algebra k R]

/-- If the values of `l` are constant functions, then `l` is a cocharacter `ψ` of `D(M)` and `tˡ` is
the loop `t^ψ` of `ψ`. -/
theorem locallyConstantLoopPoint_const {M : Type v} [CommGroup M] (ψ : M →* Multiplicative ℤ) :
    locallyConstantLoopPoint k M R
        ((LocallyConstant.constAddMonoidHom (X := PrimeSpectrum R)).toMultiplicative.comp ψ) =
      loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) := by
  refine pointsMulEquiv.injective (MonoidHom.ext fun m ↦ ?_)
  rw [pointsMulEquiv_locallyConstantLoopPoint, pointsMulEquiv_loopPoint, pairing_def,
    ← unitXPow_const]
  simp

/-- **Strictly negative loops of a diagonalizable group.** A loop of `D(M)` is strictly negative
exactly when all its values at characters lie in `negativeUnits R`. -/
theorem mem_negativeLoopSubgroup_iff {g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)} :
    g ∈ negativeLoopSubgroup k (MonoidAlgebra k M) R ↔
      ∀ m, pointsMulEquiv g m ∈ negativeUnits R := by
  have hval (m : M) : (pointsMulEquiv g m : R⸨X⸩) - 1 ∈ principalPartSubmodule R R 0 ↔
      g.ofConv (MonoidAlgebra.single m 1) -
          algebraMap k R⸨X⸩ (Coalgebra.counit (MonoidAlgebra.single m (1 : k))) ∈
        principalPartSubmodule k R 0 := by
    rw [mem_principalPartSubmodule_iff, mem_principalPartSubmodule_iff]
    simp
  refine ⟨fun h m ↦ ?_, fun h ↦ HopfAlgebra.mem_negativeLoopSubgroup_iff.2 fun x ↦ ?_⟩
  · have h' (m : M) : (pointsMulEquiv g m : R⸨X⸩) - 1 ∈ principalPartSubmodule R R 0 :=
      (hval m).2 (HopfAlgebra.mem_negativeLoopSubgroup_iff.1 h _)
    exact mem_negativeUnits_iff.2 ⟨h' m, map_inv (pointsMulEquiv g) m ▸ h' m⁻¹⟩
  · -- Both sides are linear in `x`, so it suffices to test the group elements.
    let L : MonoidAlgebra k M →ₗ[k] R⸨X⸩ :=
      g.ofConv.toLinearMap - Algebra.linearMap k R⸨X⸩ ∘ₗ Coalgebra.counit
    have hL (y : MonoidAlgebra k M) :
        L y = g.ofConv y - algebraMap k R⸨X⸩ (Coalgebra.counit y) := by simp [L]
    rw [← hL]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => exact map_add L x y ▸ add_mem hx hy
    | single m a =>
      have hs : MonoidAlgebra.single m a = a • MonoidAlgebra.single m (1 : k) := by simp
      rw [hs, map_smul, hL]
      exact Submodule.smul_mem _ _ ((hval m).1 (mem_negativeUnits_iff.1 (h m)).1)

/-- Over a reduced ring the only strictly negative loop of `D(M)` is the identity. -/
theorem negativeLoopSubgroup_eq_bot [IsReduced R] :
    negativeLoopSubgroup k (MonoidAlgebra k M) R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦
    pointsMulEquiv.injective (MonoidHom.ext fun m ↦ ?_)
  have h := mem_negativeLoopSubgroup_iff.1 hg m
  rw [negativeUnits_eq_bot, Subgroup.mem_bot] at h
  rw [h, map_one, one_apply]

/-- The product homomorphism underlying `loopFactorizationEquiv`. -/
private noncomputable def loopFactorizationHom :
    (M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) ×
        negativeLoopSubgroup k (MonoidAlgebra k M) R × WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧) →*
      WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩) :=
  (locallyConstantLoopPoint k M R).coprod <|
    (negativeLoopSubgroup k (MonoidAlgebra k M) R).subtype.coprod
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k))

/-- On values at characters, the factorization of loops is that of units. -/
private theorem pointsMulEquiv_loopFactorizationHom
    (x : (M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) ×
      negativeLoopSubgroup k (MonoidAlgebra k M) R × WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧))
    (m : M) :
    pointsMulEquiv (loopFactorizationHom x) m =
      unitsMulEquiv R (x.1 m, ⟨_, mem_negativeLoopSubgroup_iff.1 x.2.1.property m⟩,
        pointsMulEquiv x.2.2 m) := by
  have hpos (v : R⟦X⟧ˣ) : Units.map (HahnSeries.ofPowerSeriesAlg ℤ k).toMonoidHom v =
      Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v := Units.ext (by simp)
  simp only [unitsMulEquiv_apply, loopFactorizationHom, MonoidHom.coprod_apply, map_mul, mul_apply,
    pointsMulEquiv_locallyConstantLoopPoint, Subgroup.subtype_apply, pointsMulEquiv_mapValue,
    MonoidHom.comp_apply, hpos]

private theorem loopFactorizationHom_bijective :
    Function.Bijective (loopFactorizationHom (k := k) (M := M) (R := R)) := by
  refine ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · have h (m : M) := (unitsMulEquiv R).injective <|
      (pointsMulEquiv_loopFactorizationHom x m).symm.trans <|
        (congrArg (fun g ↦ pointsMulEquiv (R := k) g m) hxy).trans
          (pointsMulEquiv_loopFactorizationHom y m)
    simp only [Prod.ext_iff, Subtype.ext_iff] at h
    exact Prod.ext (MonoidHom.ext fun m ↦ (h m).1) <| Prod.ext
      (Subtype.ext (pointsMulEquiv.injective (MonoidHom.ext fun m ↦ (h m).2.1)))
      (pointsMulEquiv.injective (MonoidHom.ext fun m ↦ (h m).2.2))
  · let c := (unitsMulEquiv R).symm.toMonoidHom.comp (pointsMulEquiv g)
    let w : M →* negativeUnits R := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp c)
    have hw : (pointsMulEquiv (R := k)).symm ((negativeUnits R).subtype.comp w) ∈
        negativeLoopSubgroup k (MonoidAlgebra k M) R :=
      mem_negativeLoopSubgroup_iff.2 fun m ↦ by
        rw [MulEquiv.apply_symm_apply]
        exact (w m).property
    refine ⟨((MonoidHom.fst _ _).comp c, ⟨_, hw⟩,
      pointsMulEquiv.symm ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp c))),
      pointsMulEquiv.injective (MonoidHom.ext fun m ↦ ?_)⟩
    rw [pointsMulEquiv_loopFactorizationHom, ← (unitsMulEquiv R).eq_symm_apply]
    simp only [MulEquiv.apply_symm_apply]
    -- The left side is the triple of the components of `c m`, by the definition of composition.
    rfl

variable (k M R) in
/-- **The loops of a diagonalizable group.** Every loop is uniquely the product of a loop `tˡ`, a
strictly negative loop and a positive loop. -/
noncomputable def loopFactorizationEquiv :
    (M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) ×
        negativeLoopSubgroup k (MonoidAlgebra k M) R × WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧) ≃*
      WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩) :=
  MulEquiv.ofBijective loopFactorizationHom loopFactorizationHom_bijective

/-- The factorization sends `(l, n, p)` to `tˡ n p`. -/
@[simp]
theorem loopFactorizationEquiv_apply
    (x : (M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) ×
      negativeLoopSubgroup k (MonoidAlgebra k M) R × WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)) :
    loopFactorizationEquiv k M R x = locallyConstantLoopPoint k M R x.1 *
      (x.2.1 * AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) x.2.2) :=
  (rfl)

/-- On values at characters, the factorization of loops is that of units. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_loopFactorizationEquiv
    (x : (M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) ×
      negativeLoopSubgroup k (MonoidAlgebra k M) R × WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧))
    (m : M) :
    pointsMulEquiv (loopFactorizationEquiv k M R x) m =
      unitsMulEquiv R (x.1 m, ⟨_, mem_negativeLoopSubgroup_iff.1 x.2.1.property m⟩,
        pointsMulEquiv x.2.2 m) := by
  rw [loopFactorizationEquiv, MulEquiv.ofBijective_apply, pointsMulEquiv_loopFactorizationHom]

/-- The component `l` of a loop `g = tˡ n p` sends a character `m` to the order of the unit
`g(m)`. -/
@[simp]
theorem loopFactorizationEquiv_symm_apply_fst_apply (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩))
    (m : M) :
    ((loopFactorizationEquiv k M R).symm g).1 m =
      unitOrderLocallyConstant R (pointsMulEquiv g m) := by
  obtain ⟨x, rfl⟩ := (loopFactorizationEquiv k M R).surjective g
  rw [MulEquiv.symm_apply_apply, ← unitsMulEquiv_symm_apply_fst,
    pointsMulEquiv_loopFactorizationEquiv, MulEquiv.symm_apply_apply]

/-- The strictly negative component `n` of a loop `g = tˡ n p` sends a character `m` to the
component of the unit `g(m)` in `negativeUnits R`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_loopFactorizationEquiv_symm_apply_snd_fst
    (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) (m : M) :
    pointsMulEquiv (((loopFactorizationEquiv k M R).symm g).2.1 :
        WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) m =
      ((unitsMulEquiv R).symm (pointsMulEquiv g m)).2.1 := by
  obtain ⟨x, rfl⟩ := (loopFactorizationEquiv k M R).surjective g
  rw [MulEquiv.symm_apply_apply, pointsMulEquiv_loopFactorizationEquiv, MulEquiv.symm_apply_apply]

/-- The positive component `p` of a loop `g = tˡ n p` sends a character `m` to the component of the
unit `g(m)` in `R⟦t⟧ˣ`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_loopFactorizationEquiv_symm_apply_snd_snd
    (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) (m : M) :
    pointsMulEquiv ((loopFactorizationEquiv k M R).symm g).2.2 m =
      ((unitsMulEquiv R).symm (pointsMulEquiv g m)).2.2 := by
  obtain ⟨x, rfl⟩ := (loopFactorizationEquiv k M R).surjective g
  rw [MulEquiv.symm_apply_apply, pointsMulEquiv_loopFactorizationEquiv, MulEquiv.symm_apply_apply]

/-- **The factorization is natural in `R`.** An algebra map `f : R →ₐ[k] S` acts on the three
factors of a loop separately. -/
theorem mapValue_loopFactorizationEquiv {S : Type w'} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (x : (M →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) ×
      negativeLoopSubgroup k (MonoidAlgebra k M) R × WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)) :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) (loopFactorizationEquiv k M R x) =
      loopFactorizationEquiv k M S
        ((LocallyConstant.comapAddMonoidHom ⟨PrimeSpectrum.comap (f : R →+* S),
            PrimeSpectrum.continuous_comap _⟩).toMultiplicative.comp x.1,
          ⟨_, negativeLoopSubgroup_le_comap_mapValue f x.2.1.property⟩,
          AlgHom.mapValue (PowerSeries.mapAlgHom f) x.2.2) := by
  simp only [loopFactorizationEquiv_apply, map_mul, mapValue_locallyConstantLoopPoint,
    AlgHom.mapValue_mapValue, HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg]

end Factorization

end DiagonalizableGroup

end TauCeti
