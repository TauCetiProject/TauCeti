/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Negative
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Basic
public import TauCeti.RingTheory.LaurentSeries.Units

/-!
# Loop factorization for diagonalizable groups over an arbitrary ring

For a commutative group `M`, let `D(M)` be the diagonalizable group with character group `M` over a
commutative ring `k`. Its points in a commutative `k`-algebra `A` are the characters `M →* Aˣ`. For
`M = ℤⁿ` the group is a split torus. The statements below hold for every group `M`, with `D(M)(A)`
read as the group of characters `M →* Aˣ`; these are the points of the diagonalizable group of the
abelianization of `M`. No condition is put on the commutative `k`-algebra `R` of coefficients: it
can have nilpotent elements and a disconnected spectrum.

This file describes the loops `D(M)(R⸨t⸩)`. For a homomorphism `l` from `M` to the locally constant
functions `Spec R → ℤ`, there is a loop `tˡ`, which over the clopen subsets of `Spec R` on which
`l m` is constant sends `m` to a power of `t`. Every loop is uniquely the product of a loop `tˡ`, a
strictly negative loop and a positive loop. As the first two are polynomial loops, every loop is the
product of a polynomial loop and a positive loop. It follows that the comparison of coset spaces
`D(M)(R[t, t⁻¹]) / D(M)(R[t]) → D(M)(R⸨t⸩) / D(M)(R⟦t⟧)` is bijective.

A loop is a character `M →* R⸨t⸩ˣ`, and the statements follow from the direct product decomposition
`TauCeti.LaurentSeries.unitsMulEquiv` of `R⸨t⸩ˣ`: the components of a character are characters.

If `R` is reduced, the only strictly negative loop is the identity. If `R` is a domain, the
functions `l m` are moreover constant, and the decomposition is that of
`TauCeti.DiagonalizableGroup.exists_eq_loopPoint_mul`.

The statement of the loop factorization and its use for the coset spaces follow the treatment of
`GLₙ` over a field in `TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.GeneralLinear`.

## Main definitions

* `TauCeti.DiagonalizableGroup.locallyConstantLoopPoint k M R`: the homomorphism `l ↦ tˡ`.
* `TauCeti.DiagonalizableGroup.loopFactorizationEquiv k M R`: the decomposition of the group of
  loops as a direct product.

## Main results

* `TauCeti.DiagonalizableGroup.mem_negativeLoopSubgroup_iff`: a loop is strictly negative exactly
  when its values at the characters lie in `TauCeti.LaurentSeries.negativeUnits R`.
* `TauCeti.DiagonalizableGroup.negativeLoopSubgroup_eq_bot`: over a reduced ring the only strictly
  negative loop is the identity.
* `TauCeti.DiagonalizableGroup.mapValue_locallyConstantLoopPoint` and
  `TauCeti.DiagonalizableGroup.mapValue_loopFactorizationEquiv`: naturality in `R`.
* `TauCeti.DiagonalizableGroup.exists_polynomialLoop_mul_positiveLoop`: every loop is the product of
  a polynomial loop and a positive loop.
* `TauCeti.DiagonalizableGroup.polynomialLoopCosetToLoopCoset_app_bijective`: the comparison of
  coset spaces is bijective.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 1.
-/

public section

open CategoryTheory WithConv TauCeti.HopfAlgebra TauCeti.Cocharacter TauCeti.LaurentSeries
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u v w w'

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.DiagonalizableGroup

section Points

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

/-- A loop whose values at characters are Laurent polynomials is a polynomial loop. -/
private theorem mem_range_mapValue_toLaurentSeriesAlgHom {R : Type w} [CommSemiring R] [Algebra k R]
    {g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)}
    (h : ∀ m, pointsMulEquiv g m ∈ (Units.map (LaurentPolynomial.toLaurentSeries (R := R) :
      R[T;T⁻¹] →* R⸨X⸩)).range) :
    g ∈ (AlgHom.mapValue (H := MonoidAlgebra k M)
      (LaurentPolynomial.toLaurentSeriesAlgHom k : R[T;T⁻¹] →ₐ[k] R⸨X⸩)).range := by
  have hinj : Function.Injective (LaurentPolynomial.toLaurentSeriesAlgHom (R := R) k) := by
    rw [LaurentPolynomial.coe_toLaurentSeriesAlgHom]
    exact LaurentPolynomial.toLaurentSeries_injective
  refine MonoidHom.mem_range.2 (MonoidHom.mem_mrange.1
    ((mem_mrange_mapValue_iff_forall_pointsMulEquiv hinj).2 fun m ↦ ?_))
  obtain ⟨a, ha⟩ := h m
  exact ⟨a, by simpa using congrArg Units.val ha⟩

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

/-- The component `l` of a loop `g = tˡ n p` sends a character `m` to the order of the unit
`g(m)`. -/
@[simp]
theorem loopFactorizationEquiv_symm_apply_fst_apply (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩))
    (m : M) :
    ((loopFactorizationEquiv k M R).symm g).1 m =
      unitOrderLocallyConstant R (pointsMulEquiv g m) := by
  obtain ⟨x, rfl⟩ := (loopFactorizationEquiv k M R).surjective g
  rw [MulEquiv.symm_apply_apply, ← unitsMulEquiv_symm_apply_fst, loopFactorizationEquiv,
    MulEquiv.ofBijective_apply, pointsMulEquiv_loopFactorizationHom, MulEquiv.symm_apply_apply]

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

end Points

variable (k : Type u) (M : Type v) [CommRing k] [Group M] (R : CommAlgCat.{w} k)

/-- **Loop factorization for diagonalizable groups.** Over every commutative `k`-algebra, a loop of
`D(M)` is the product of a polynomial loop and a positive loop. -/
theorem exists_polynomialLoop_mul_positiveLoop
    (g : (loopGroup k (MonoidAlgebra k M)).obj R) :
    ∃ (p : (polynomialLoopGroup k (MonoidAlgebra k M)).obj R)
      (q : (positiveLoopGroup k (MonoidAlgebra k M)).obj R),
      (polynomialLoopToLoop k (MonoidAlgebra k M)).app R p *
        (positiveLoopToLoop k (MonoidAlgebra k M)).app R q = g := by
  obtain ⟨⟨l, n, q⟩, hg⟩ := (loopFactorizationEquiv k M R).surjective g
  obtain ⟨p, hp⟩ := mul_mem
    (mem_range_mapValue_toLaurentSeriesAlgHom (g := locallyConstantLoopPoint k M R l) fun m ↦ by
      rw [pointsMulEquiv_locallyConstantLoopPoint]
      exact unitXPow_mem_range_map_toLaurentSeries _)
    (mem_range_mapValue_toLaurentSeriesAlgHom (g := n.val) fun m ↦
      negativeUnits_le_range_map_toLaurentSeries (mem_negativeLoopSubgroup_iff.1 n.property m))
  refine ⟨p, q, ?_⟩
  simp only [polynomialLoopToLoop_app_hom, positiveLoopToLoop_app_hom]
  rw [← hg, loopFactorizationEquiv_apply, ← mul_assoc, ← hp]
  -- The bundled loop group uses the convolution multiplication on these Hopf points.
  rfl

/-- **Polynomial and formal loops of a diagonalizable group have the same cosets.** The comparison
`D(M)(R[t, t⁻¹]) / D(M)(R[t]) → D(M)(R⸨t⸩) / D(M)(R⟦t⟧)` is bijective over every commutative
`k`-algebra. -/
theorem polynomialLoopCosetToLoopCoset_app_bijective :
    Function.Bijective
      ((polynomialLoopCosetToLoopCoset.{u, max u v, w, w'} k (MonoidAlgebra k M)).app R) :=
  (polynomialLoopCosetToLoopCoset_app_bijective_iff _ _ _).2
    (exists_polynomialLoop_mul_positiveLoop k M R)

end TauCeti.DiagonalizableGroup
