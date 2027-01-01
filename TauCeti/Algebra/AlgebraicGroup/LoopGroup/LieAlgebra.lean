/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Commutator
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Values
public import TauCeti.RingTheory.HahnSeries.DualNumber
public import TauCeti.RingTheory.LaurentSeries.Lattice

/-!
# The Lie algebra of the formal loop group

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`, and `LG(R) = G(R⸨t⸩)` its formal loop group. The Lie algebra of `LG` at a commutative
`k`-algebra `R` is computed by dual-number points: it is the kernel `loopTangentKer k H R` of the
reduction `LG(R[ε]) → LG(R)` along `ε ↦ 0`, the loops over `R[ε]` that are the identity modulo
`ε`.

Laurent series over `R[ε]` are dual numbers over `R⸨t⸩` (`HahnSeries.dualNumberEquiv`), so
`LG(R[ε]) = G(R⸨t⸩[ε])`, and the points of `G(R⸨t⸩[ε])` over the identity are the points
`1 + ε x` of the tangent vectors `x` of `G` with values in `R⸨t⸩`
(`Derivation.mem_ker_mapValue_fstHom_iff`). Hence `derivationMulEquivLoopTangentKer k H R`
identifies `Lie(LG)(R)` with `Lie(G)(R⸨t⸩)`, the derivations of `H` at the counit with values in
`R⸨t⸩`, products of loops corresponding to sums of tangent vectors. This is the tangent space in
which connections `d + A dt` on the punctured formal disc take their values. The identification
is natural in `R` (`mapValue_mapAlgHom_dualNumberMap_derivationMulEquivLoopTangentKer`), and a
homomorphism of groups acts on these loops by its differential
(`mapDomain_derivationMulEquivLoopTangentKer`).

The kernel is an abelian group under multiplication of loops, and written additively it is a Lie
algebra over `R⸨t⸩`, by transport of the convolution bracket of `Lie(G)(R⸨t⸩)`
(`Derivation.instLieRingCounitAlgebra`). This bracket is not visible in `LG(R[ε])`, where the loops
in the kernel commute. It is second-order data: over `R[ε][ε]`, with `ε₁ = inl ε` and `ε₂ = ε`, the
commutator of loops is

  `(1 + ε₁ x) (1 + ε₂ y) (1 + ε₁ x)⁻¹ (1 + ε₂ y)⁻¹ = 1 + ε₁ ε₂ ⁅x, y⁆`,

and this characterizes the bracket (`eq_lie_iff_commutatorElement_loopTangentKer`), so the
bracket is determined by the group functor `LG`. Change of coefficients and homomorphisms of groups
preserve it.

When the augmentation cotangent space of `H` is finite projective over `k`, so that `𝔤 = Lie(G)` is
its dual, `tensorLieEquivLoopTangentKer k H R` writes `Lie(LG)(R) = R⸨t⸩ ⊗[k] 𝔤 = 𝔤⸨t⸩` as Lie
algebras: the tensor `f ⊗ ξ` is the loop `1 + ε f ξ`, and the bracket is the coefficientwise bracket
`⁅f ⊗ ξ, f' ⊗ ξ'⁆ = f f' ⊗ ⁅ξ, ξ'⁆`.

Nothing here needs `k` to be a field or `R` to be reduced. The identification of Laurent series
over `R[ε]` with dual numbers over `R⸨t⸩` uses that `R[ε]` is free of rank two over `R`; for an
arbitrary `R`-algebra, Laurent series need not commute with the tensor product in this way.

## Main definitions

* `TauCeti.HopfAlgebra.loopTangentKer k H R`: the kernel of `LG(R[ε]) → LG(R)`.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer k H R`: the tangent vectors of `G` with
  values in `R⸨t⸩` are the kernel `loopTangentKer k H R`, by `x ↦ 1 + ε x`.
* `TauCeti.HopfAlgebra.derivationLieEquivLoopTangentKer k H R`: the same map as an isomorphism of
  Lie algebras over `R⸨t⸩`.
* `TauCeti.HopfAlgebra.loopTangentKerMap H f`: change of coefficients on `Lie(LG)`.
* `TauCeti.HopfAlgebra.loopTangentKerMapDomain R φ`: the differential of a homomorphism of loop
  groups, as a homomorphism of Lie algebras.
* `TauCeti.HopfAlgebra.tensorLieEquivLoopTangentKer k H R`: for finite projective cotangent space,
  `R⸨t⸩ ⊗[k] 𝔤` is the Lie algebra `loopTangentKer k H R`.

## Main results

* `Derivation.mem_range_mapValue_ofPowerSeriesAlg_iff`,
  `Derivation.mapValue_mapAlgHom_mem_range_mapValue_ofPowerSeriesAlg_iff`: a tangent vector with
  values in `R⸨t⸩` comes from `R⟦t⟧` exactly when its values have no polar part, and this can be
  tested after an injective map of coefficients.
* `Derivation.sum_single_smul_mapValue_toAlgHom_mapValueLinear_coeff`: a tangent vector over `R⸨t⸩`
  with only finitely many nonzero coefficients is the sum of the corresponding monomials.
* `TauCeti.HopfAlgebra.mem_loopTangentKer_iff`: a loop over `R[ε]` lies in the kernel exactly when
  its coefficientwise classical part is the identity loop.
* `TauCeti.HopfAlgebra.coeff_derivationMulEquivLoopTangentKer_apply_ofConv`: the coefficients of
  `1 + ε x`.
* `TauCeti.HopfAlgebra.map_sndHom_derivationMulEquivLoopTangentKer_apply_ofConv`: the infinitesimal
  part of `1 + ε x` is `x`.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer_symm_apply`: the tangent vector of a loop
  in the kernel is the coefficientwise infinitesimal part of its values.
* `TauCeti.HopfAlgebra.mapValue_mapAlgHom_dualNumberMap_derivationMulEquivLoopTangentKer`:
  naturality in `R`.
* `TauCeti.HopfAlgebra.exists_forall_mapValue_mapAlgHom_eq_derivationMulEquivLoopTangentKer`: a
  finite sum of tangent vectors with parameters in a module `N` is given by a loop over the
  square-zero extension `k ⊕ N`.
* `TauCeti.HopfAlgebra.mapDomain_derivationMulEquivLoopTangentKer`: a homomorphism of groups acts
  on the Lie algebra of the loop group by its differential.
* `TauCeti.HopfAlgebra.mapValue_mapAlgHom_inlAlgHom_mul_derivationMulEquivLoopTangentKer`:
  conjugation by a loop over `R` is the adjoint action on `x`.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer_mem_range_positiveLoopToLoop_iff`: the loop
  `1 + ε x` is positive exactly when `x` has values in `R⟦t⟧`.
* `TauCeti.HopfAlgebra.commutatorElement_mapValue_loopTangentKer`: the bracket is a commutator of
  loops, for any two square-zero parameters.
* `TauCeti.HopfAlgebra.eq_lie_iff_commutatorElement_loopTangentKer`: commutators of loops over
  `R[ε][ε]` characterize the bracket.
* `TauCeti.HopfAlgebra.lie_tensorLieEquivLoopTangentKer_tmul`: the bracket is coefficientwise.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1: the loop group and its Lie algebra `𝔤⸨t⸩`.
* J. S. Milne, *Algebraic Groups* (2017), §10.a: the Lie algebra as the kernel of `G(R[ε]) → G(R)`.
-/

public section

open TauCeti CategoryTheory WithConv TrivSqZeroExt
open scoped LaurentSeries PowerSeries DualNumber TensorProduct commutatorElement

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace Derivation

variable {k : Type u} [CommSemiring k] {H : Type v} [CommSemiring H] [Bialgebra k H]
  {R : Type w} [Semiring R] [Algebra k R]

/-- **Regularity of tangent vectors over Laurent series.** A tangent vector of `G` with values in
`R⸨t⸩` comes from one with values in `R⟦t⟧` exactly when its values have no polar part. This is the
infinitesimal version of `TauCeti.HopfAlgebra.mem_range_positiveLoopToLoop_app_iff`. -/
theorem mem_range_mapValue_ofPowerSeriesAlg_iff
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)} :
    x ∈ LinearMap.range (mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) ↔
      ∀ h : H, ∀ n < 0, (Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩ (x h)).coeff n = 0 := by
  rw [mem_range_mapValue_iff HahnSeries.ofPowerSeries_injective]
  simp only [AlgHom.mem_range', HahnSeries.coe_ofPowerSeriesAlg,
    TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff]

/-- Restriction of tangent vectors from `R⟦t⟧` to `R⸨t⸩` commutes with change of coefficients along
a `k`-algebra map `φ : R → S`. -/
theorem mapValue_mapAlgHom_mapValue_ofPowerSeriesAlg {S : Type*} [Semiring S] [Algebra k S]
    (φ : R →ₐ[k] S) (x : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    mapValue (HahnSeries.mapAlgHom φ) (mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) x) =
      mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) (mapValue (PowerSeries.mapAlgHom φ) x) := by
  rw [mapValue_mapValue, HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg, mapValue_mapValue]

/-- **Regularity of tangent vectors descends along injective maps** `f : R → S` of coefficients. -/
theorem mapValue_mapAlgHom_mem_range_mapValue_ofPowerSeriesAlg_iff {S : Type*} [Semiring S]
    [Algebra k S] {f : R →ₐ[k] S} (hf : Function.Injective f)
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)} :
    mapValue (HahnSeries.mapAlgHom f) x ∈
        LinearMap.range (mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) ↔
      x ∈ LinearMap.range (mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) := by
  rw [mem_range_mapValue_ofPowerSeriesAlg_iff, mem_range_mapValue_ofPowerSeriesAlg_iff]
  refine forall₃_congr fun h n _ ↦ ?_
  rw [mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map,
    HahnSeries.mapAlgHom_apply, HahnSeries.map_coeff]
  exact map_eq_zero_iff f hf

section Coefficients

variable {R : Type w} [CommSemiring R] [Algebra k R]

/-- The value at `h` of the coefficient of `tᵐ` in a tangent vector `x` over `R⸨t⸩` is the
coefficient of `tᵐ` in the value of `x` at `h`. -/
theorem algEquivSelf_mapValueLinear_coeff_apply (m : ℤ)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf k H R
        (mapValueLinear (HahnSeries.coeff.linearMap m) x h) =
      (Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩ (x h)).coeff m :=
  algEquivSelf_mapValueLinear_apply _ _ _

/-- The value at `h` of the tangent vector `a tⁿ x`, for a tangent vector `x` over `R`, is
`a x(h) tⁿ`. -/
theorem algEquivSelf_single_smul_mapValue_toAlgHom_apply (n : ℤ) (a : R)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R)) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩
        (((HahnSeries.single n a : R⸨X⸩) • mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) x) h) =
      HahnSeries.single n (a * Bialgebra.CounitAlgebra.algEquivSelf k H R (x h)) := by
  rw [algEquivSelf_derivation_smul_apply, mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map,
    IsScalarTower.toAlgHom_apply, HahnSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
    HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero]

/-- For a tangent vector `x` over `R`, the coefficient of `tᵐ` in the tangent vector `tⁿ x` is `x`
if `m = n`, and zero otherwise. -/
theorem mapValueLinear_coeff_single_one_smul_mapValue_toAlgHom (m n : ℤ)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R)) :
    mapValueLinear (HahnSeries.coeff.linearMap m)
        ((HahnSeries.single n 1 : R⸨X⸩) • mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) x) =
      if m = n then x else 0 := by
  refine Derivation.ext fun h ↦ (Bialgebra.CounitAlgebra.algEquivSelf k H R).injective ?_
  rw [algEquivSelf_mapValueLinear_coeff_apply, algEquivSelf_single_smul_mapValue_toAlgHom_apply,
    one_mul]
  split_ifs with hmn
  · rw [hmn, HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne hmn, zero_apply, map_zero]

/-- A tangent vector over `R⸨t⸩` with only finitely many nonzero coefficients is the sum of the
corresponding monomials. -/
theorem sum_single_smul_mapValue_toAlgHom_mapValueLinear_coeff
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)} {s : Finset ℤ}
    (hs : ∀ m ∉ s, mapValueLinear (HahnSeries.coeff.linearMap (V := R) (R := k) m) x = 0) :
    ∑ m ∈ s, (HahnSeries.single m 1 : R⸨X⸩) • mapValue (IsScalarTower.toAlgHom k R R⸨X⸩)
      (mapValueLinear (HahnSeries.coeff.linearMap m) x) = x := by
  refine Derivation.ext fun h ↦ (Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩).injective <|
    HahnSeries.ext <| funext fun n ↦ ?_
  rw [← algEquivSelf_mapValueLinear_coeff_apply, ← algEquivSelf_mapValueLinear_coeff_apply, map_sum]
  simp only [mapValueLinear_coeff_single_one_smul_mapValue_toAlgHom, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [hs n hn]

end Coefficients

end Derivation

namespace TauCeti.HopfAlgebra

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [_root_.HopfAlgebra k H]
  (R : Type w) [CommRing R] [Algebra k R]

/-- The **tangent kernel** of the formal loop group at `R`: the loops over the dual numbers `R[ε]`,
points of `G(R[ε]⸨t⸩)`, that are the identity modulo `ε`. This is the kernel of the reduction
`LG(R[ε]) → LG(R)` along `ε ↦ 0` (`loopTangentKer_eq_ker`), the Lie algebra of `LG` at `R` as a
group under multiplication of loops. -/
noncomputable def loopTangentKer : Subgroup (WithConv (H →ₐ[k] R[ε]⸨X⸩)) :=
  (AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (fstHom k R R))).ker

/-- The tangent kernel is the kernel of the reduction `LG(R[ε]) → LG(R)` along `ε ↦ 0`. -/
theorem loopTangentKer_eq_ker :
    loopTangentKer k H R = ((loopGroup k H).map (CommAlgCat.ofHom (fstHom k R R))).hom.ker :=
  congrArg MonoidHom.ker <| MonoidHom.ext fun g ↦
    (loopGroup_map_apply k H (CommAlgCat.ofHom (fstHom k R R)) g).symm

variable {k H R} in
/-- A loop over `R[ε]` lies in the tangent kernel exactly when the classical parts of its
coefficients form the identity loop. -/
theorem mem_loopTangentKer_iff {g : WithConv (H →ₐ[k] R[ε]⸨X⸩)} :
    g ∈ loopTangentKer k H R ↔
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (fstHom k R R)) g = 1 :=
  MonoidHom.mem_ker

/-- The loop `1 + ε x` of a tangent vector `x` with values in `R⸨t⸩`, as a homomorphism. -/
private noncomputable def loopTangentHom :
    Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) →*
      WithConv (H →ₐ[k] R[ε]⸨X⸩) where
  toFun x := AlgHom.mapValue (HahnSeries.dualNumberEquiv k).symm.toAlgHom
    x.toAdd.dualNumberPoint
  map_one' := by rw [toAdd_one, Derivation.dualNumberPoint_zero, map_one]
  map_mul' x y := by rw [toAdd_mul, Derivation.dualNumberPoint_add, map_mul]

private theorem loopTangentHom_apply
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) :
    loopTangentHom k H R x =
      AlgHom.mapValue (HahnSeries.dualNumberEquiv k).symm.toAlgHom x.toAdd.dualNumberPoint :=
  (rfl)

private theorem loopTangentHom_mem
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) :
    loopTangentHom k H R x ∈ loopTangentKer k H R := by
  rw [mem_loopTangentKer_iff, loopTangentHom_apply, AlgHom.mapValue_mapValue,
    HahnSeries.mapAlgHom_fstHom_comp_dualNumberEquiv_symm]
  exact Derivation.mapValue_fstHom_dualNumberPoint _

private theorem loopTangentHom_injective : Function.Injective (loopTangentHom k H R) := by
  intro x y hxy
  rw [loopTangentHom_apply, loopTangentHom_apply] at hxy
  exact Multiplicative.toAdd.injective <| Derivation.dualNumberPoint_injective <|
    AlgHom.mapValue_injective (HahnSeries.dualNumberEquiv k).symm.injective hxy

private theorem exists_loopTangentHom_eq {g : WithConv (H →ₐ[k] R[ε]⸨X⸩)}
    (hg : g ∈ loopTangentKer k H R) : ∃ x, loopTangentHom k H R x = g := by
  -- The point of `G(R⸨t⸩[ε])` read off from `g` lies over the identity, so it is some `1 + ε x`.
  have hg' : AlgHom.mapValue (HahnSeries.dualNumberEquiv k).toAlgHom g ∈
      (AlgHom.mapValue (H := H) (fstHom k R⸨X⸩ R⸨X⸩)).ker := by
    rw [MonoidHom.mem_ker, AlgHom.mapValue_mapValue, HahnSeries.fstHom_comp_dualNumberEquiv]
    exact mem_loopTangentKer_iff.1 hg
  obtain ⟨x, hx⟩ := Derivation.mem_ker_mapValue_fstHom_iff.1 hg'
  refine ⟨.ofAdd x, ?_⟩
  rw [loopTangentHom_apply, toAdd_ofAdd, hx, AlgHom.mapValue_mapValue, AlgEquiv.symm_comp,
    AlgHom.mapValue_id, MonoidHom.id_apply]

/-- **The Lie algebra of the formal loop group.** The tangent vectors of `G` with values in
`R⸨t⸩`, the derivations of `H` at the counit, are the loops over `R[ε]` that are the identity
modulo `ε`: the tangent vector `x` is the loop `1 + ε x`, read through
`R⸨t⸩[ε] = R[ε]⸨t⸩`. Sums of tangent vectors correspond to products of loops. -/
noncomputable def derivationMulEquivLoopTangentKer :
    Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) ≃* loopTangentKer k H R :=
  MulEquiv.ofBijective ((loopTangentHom k H R).codRestrict _ (loopTangentHom_mem k H R))
    ⟨fun _ _ h ↦ loopTangentHom_injective k H R (congrArg Subtype.val h),
      fun g ↦ (exists_loopTangentHom_eq k H R g.property).imp fun _ hx ↦ Subtype.ext hx⟩

variable {k H R}

/-- The loop of a tangent vector `x` is the point `1 + ε x` of `G(R⸨t⸩[ε])`, read in
`G(R[ε]⸨t⸩)`. -/
theorem coe_derivationMulEquivLoopTangentKer_apply
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) :
    (derivationMulEquivLoopTangentKer k H R x : WithConv (H →ₐ[k] R[ε]⸨X⸩)) =
      AlgHom.mapValue (HahnSeries.dualNumberEquiv k).symm.toAlgHom
        x.toAdd.dualNumberPoint :=
  (rfl)

/-- **The coefficients of `1 + ε x`.** The `n`-th coefficient of the value at `h` of the loop of a
tangent vector `x` has the `n`-th coefficient of `counit h` as classical part and the `n`-th
coefficient of `x h` as infinitesimal part. -/
@[simp]
theorem coeff_derivationMulEquivLoopTangentKer_apply_ofConv
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) (h : H) (n : ℤ) :
    ((derivationMulEquivLoopTangentKer k H R x : WithConv (H →ₐ[k] R[ε]⸨X⸩)).ofConv h).coeff n =
      inl ((algebraMap k R⸨X⸩ (Coalgebra.counit h)).coeff n) +
        inr ((Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩ (x.toAdd h)).coeff n) := by
  simp [coe_derivationMulEquivLoopTangentKer_apply, AlgHom.mapValue_apply,
    HahnSeries.coeff_dualNumberEquiv_symm, Derivation.dualNumberPoint_apply,
    -Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **The infinitesimal part of `1 + ε x`** is `x`: the series of infinitesimal parts of the
coefficients of its value at `h` is `x h`. -/
@[simp]
theorem map_sndHom_derivationMulEquivLoopTangentKer_apply_ofConv
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) (h : H) :
    ((derivationMulEquivLoopTangentKer k H R x : WithConv (H →ₐ[k] R[ε]⸨X⸩)).ofConv h).map
        ((sndHom R R).restrictScalars k) =
      Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩ (x.toAdd h) := by
  ext n
  rw [HahnSeries.map_coeff, coeff_derivationMulEquivLoopTangentKer_apply_ofConv]
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **The tangent vector of a loop in the kernel** is the coefficientwise infinitesimal part of
its values. -/
@[simp]
theorem derivationMulEquivLoopTangentKer_symm_apply (g : loopTangentKer k H R) (h : H) :
    ((derivationMulEquivLoopTangentKer k H R).symm g).toAdd h =
      (Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩).symm
        ((g.val.ofConv h).map ((sndHom R R).restrictScalars k)) := by
  obtain ⟨x, rfl⟩ := (derivationMulEquivLoopTangentKer k H R).surjective g
  rw [MulEquiv.symm_apply_apply, AlgEquiv.eq_symm_apply,
    map_sndHom_derivationMulEquivLoopTangentKer_apply_ofConv]

/-- **Change of coefficients and of the infinitesimal parameter.** Let `χ : R[ε] →ₐ[k] S[ε]` be a
homomorphism which is `f : R →ₐ[k] S` on constants and sends `ε` to `s ε`. The map `LG(χ)` carries
the loop `1 + ε x` to the loop `1 + ε s (f ∘ x)`. -/
theorem mapValue_mapAlgHom_derivationMulEquivLoopTangentKer_of_eps {S : Type*} [CommRing S]
    [Algebra k S] {χ : R[ε] →ₐ[k] S[ε]} {f : R →ₐ[k] S} {s : S}
    (hχ : χ.comp (inlAlgHom k R R) = (inlAlgHom k S S).comp f) (hs : χ ε = inr s)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) χ)
        (derivationMulEquivLoopTangentKer k H R (.ofAdd x) : WithConv (H →ₐ[k] R[ε]⸨X⸩)) =
      derivationMulEquivLoopTangentKer k H S
        (.ofAdd (HahnSeries.C (Γ := ℤ) s • Derivation.mapValue (HahnSeries.mapAlgHom f) x)) := by
  have hinl (r : R) : χ (inl r) = inl (f r) := DFunLike.congr_fun hχ r
  have hinr (r : R) : χ (inr r) = inr (s * f r) := by
    rw [show (inr r : R[ε]) = inl r * ε by ext <;> simp, map_mul, hinl, hs]
    ext <;> simp [mul_comm]
  refine WithConv.ofConv_injective <| AlgHom.ext fun h ↦ HahnSeries.ext <| funext fun n ↦ ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, HahnSeries.coeff_mapAlgHom,
    coeff_derivationMulEquivLoopTangentKer_apply_ofConv, map_add, hinl, hinr,
    coeff_derivationMulEquivLoopTangentKer_apply_ofConv]
  congr 2
  · rw [← HahnSeries.coeff_mapAlgHom, AlgHom.commutes]
  · rw [toAdd_ofAdd, toAdd_ofAdd, algEquivSelf_derivation_smul_apply, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul, Derivation.mapValue_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_map, HahnSeries.coeff_mapAlgHom]

/-- **Naturality in the coefficients.** The map `LG(f[ε])` induced by a `k`-algebra map
`f : R →ₐ[k] S`, applied to both parts of the dual numbers, carries the loop `1 + ε x` to the loop
`1 + ε (f ∘ x)`, with `f` applied to the coefficients of the Laurent series. -/
theorem mapValue_mapAlgHom_dualNumberMap_derivationMulEquivLoopTangentKer {S : Type*} [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S)
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) f.dualNumberMap)
        (derivationMulEquivLoopTangentKer k H R x : WithConv (H →ₐ[k] R[ε]⸨X⸩)) =
      derivationMulEquivLoopTangentKer k H S
        (.ofAdd (Derivation.mapValue (HahnSeries.mapAlgHom f) x.toAdd)) := by
  rw [← ofAdd_toAdd x, mapValue_mapAlgHom_derivationMulEquivLoopTangentKer_of_eps (s := 1)
    f.dualNumberMap_comp_inlAlgHom f.dualNumberMap_eps, map_one, one_smul, toAdd_ofAdd]

/-- **Finite sums of tangent vectors come from one loop over a square-zero extension.** Let `n i` be
elements of a `k`-module `N` and `x i` tangent vectors of `G` with values in `k⸨t⸩`, for `i` in a
finite set `s`. There is a loop over the square-zero extension `k ⊕ N` which every homomorphism
`φ : k ⊕ N → R[ε]` with `φ (n i) = r i ε` carries to the loop `1 + ε ∑ i, r i (x i)`. -/
theorem exists_forall_mapValue_mapAlgHom_eq_derivationMulEquivLoopTangentKer {N ι : Type*}
    [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] (s : Finset ι) (n : ι → N)
    (x : ι → Derivation k H (Bialgebra.CounitAlgebra k H k⸨X⸩)) :
    ∃ q : WithConv (H →ₐ[k] (TrivSqZeroExt k N)⸨X⸩), ∀ {R : Type w} [CommRing R] [Algebra k R]
      (φ : TrivSqZeroExt k N →ₐ[k] R[ε]) (r : ι → R), (∀ i ∈ s, φ (inr (n i)) = inr (r i)) →
        AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) φ) q =
          derivationMulEquivLoopTangentKer k H R (.ofAdd (∑ i ∈ s, HahnSeries.C (Γ := ℤ) (r i) •
            Derivation.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k R)) (x i))) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, fun φ r _ ↦ by rw [map_one, Finset.sum_empty, ofAdd_zero, map_one,
      OneMemClass.coe_one]⟩
  | cons i s hi ih =>
    obtain ⟨q, hq⟩ := ih
    have hε : TrivSqZeroExt.map (LinearMap.toSpanSingleton k N (n i)) ε = inr (n i) :=
      (TrivSqZeroExt.map_inr _ 1).trans (by simp)
    refine ⟨AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ)
      (TrivSqZeroExt.map (LinearMap.toSpanSingleton k N (n i))))
        (derivationMulEquivLoopTangentKer k H k (.ofAdd (x i))).val * q, fun {R} _ _ φ r hr ↦ ?_⟩
    rw [map_mul, hq φ r fun j hj ↦ hr j (Finset.mem_cons_of_mem hj), AlgHom.mapValue_mapValue,
      ← HahnSeries.mapAlgHom_comp,
      mapValue_mapAlgHom_derivationMulEquivLoopTangentKer_of_eps (f := Algebra.ofId k R) (s := r i)
        (Subsingleton.elim _ _) (by
          rw [AlgHom.comp_apply, hε, hr i (Finset.mem_cons_self i s)]),
      Finset.sum_cons, ofAdd_add, map_mul, Subgroup.coe_mul]

/-- **The differential by dual-number points.** The homomorphism of loop groups given by a
bialgebra morphism `φ : H' →ₐc[k] H` carries the loop `1 + ε x` to the loop `1 + ε dφ(x)`, for
the differential `dφ(x) = x ∘ φ` (`TauCeti.derivationComp`). -/
theorem mapDomain_derivationMulEquivLoopTangentKer {H' : Type*} [CommRing H']
    [_root_.HopfAlgebra k H']
    (φ : H' →ₐc[k] H) (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) :
    BialgHom.mapDomain φ (derivationMulEquivLoopTangentKer k H R x : WithConv (H →ₐ[k] R[ε]⸨X⸩)) =
      derivationMulEquivLoopTangentKer k H' R (.ofAdd (derivationComp φ x.toAdd)) := by
  rw [coe_derivationMulEquivLoopTangentKer_apply, coe_derivationMulEquivLoopTangentKer_apply,
    toAdd_ofAdd,
    ← Derivation.mapDomain_dualNumberPoint]
  exact DFunLike.congr_fun (BialgHom.mapValue_mapDomain φ _) _

/-- **Conjugation by a loop over `R` is the adjoint action**: `g (1 + ε x) = (1 + ε Ad(g) x) g` for
a loop `g` over `R`, regarded as a loop over `R[ε]`. -/
theorem mapValue_mapAlgHom_inlAlgHom_mul_derivationMulEquivLoopTangentKer
    (g : WithConv (H →ₐ[k] R⸨X⸩)) (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R)) g *
        (derivationMulEquivLoopTangentKer k H R (.ofAdd x) : WithConv (H →ₐ[k] R[ε]⸨X⸩)) =
      derivationMulEquivLoopTangentKer k H R (.ofAdd (Derivation.adDerivation R⸨X⸩
          ((Bialgebra.CounitAlgebra.pointsMulEquiv k H R⸨X⸩).symm g) x)) *
        AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R)) g := by
  have hg : AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R)) g =
      AlgHom.mapValue (HahnSeries.dualNumberEquiv k).symm.toAlgHom
        (AlgHom.mapValue (inlAlgHom k R⸨X⸩ R⸨X⸩) g) := by
    rw [AlgHom.mapValue_mapValue, HahnSeries.dualNumberEquiv_symm_comp_inlAlgHom]
  simp only [coe_derivationMulEquivLoopTangentKer_apply, toAdd_ofAdd, hg, ← map_mul,
    WithConv.mapValue_inlAlgHom_mul_dualNumberPoint]

/-- The loop `1 + ε x` is a positive loop over `R[ε]` exactly when the tangent vector `x` has values
in `R⟦t⟧`. -/
theorem derivationMulEquivLoopTangentKer_mem_range_positiveLoopToLoop_iff
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)} :
    (derivationMulEquivLoopTangentKer k H R (.ofAdd x) : WithConv (H →ₐ[k] R[ε]⸨X⸩)) ∈
        ((positiveLoopToLoop k H).app (CommAlgCat.of k R[ε])).hom.range ↔
      x ∈ Bialgebra.tangentValuedIn k H (LaurentSeries.lattice k R 0) := by
  rw [mem_range_positiveLoopToLoop_app_iff, Bialgebra.mem_tangentValuedIn_iff]
  refine forall_congr' fun h ↦
    (forall₂_congr fun n hn ↦ ?_).trans LaurentSeries.mem_lattice_iff.symm
  rw [coeff_derivationMulEquivLoopTangentKer_apply_ofConv, HahnSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne, inl_zero, zero_add, toAdd_ofAdd]
  exact inr_injective.eq_iff' (inr_zero R)

/-! ### The Lie algebra structure -/

/-- Loops over `R[ε]` that are the identity modulo `ε` commute with each other: products of loops
`1 + ε x` correspond to sums of tangent vectors. -/
noncomputable instance : CommGroup (loopTangentKer k H R) :=
  { (loopTangentKer k H R).toGroup with
    mul_comm x y := (derivationMulEquivLoopTangentKer k H R).symm.injective <| by
      rw [map_mul, map_mul, mul_comm] }

/-- The `R⸨t⸩`-module structure on `Lie(LG)(R)`, transported from the tangent vectors of `G` with
values in `R⸨t⸩`: a Laurent series `f` sends `1 + ε x` to `1 + ε f x`. -/
noncomputable instance : Module R⸨X⸩ (Additive (loopTangentKer k H R)) :=
  (MulEquiv.toAdditiveRight (derivationMulEquivLoopTangentKer k H R)).symm.module R⸨X⸩

/-- The Lie bracket on `Lie(LG)(R)`, transported from the convolution bracket of tangent vectors of
`G` with values in `R⸨t⸩`. It is the bracket given by commutators of loops over second-order dual
numbers (`TauCeti.HopfAlgebra.eq_lie_iff_commutatorElement_loopTangentKer`). -/
noncomputable instance : LieRing (Additive (loopTangentKer k H R)) :=
  ((MulEquiv.toAdditiveRight (derivationMulEquivLoopTangentKer k H R)).symm.linearEquiv
    R⸨X⸩).toAddEquiv.lieRing

/-- `Lie(LG)(R)` is a Lie algebra over the Laurent series `R⸨t⸩`. -/
noncomputable instance : LieAlgebra R⸨X⸩ (Additive (loopTangentKer k H R)) :=
  ((MulEquiv.toAdditiveRight (derivationMulEquivLoopTangentKer k H R)).symm.linearEquiv
    R⸨X⸩).lieAlgebra

variable (k H R) in
/-- **The Lie algebra of the formal loop group**, as a Lie algebra: `x ↦ 1 + ε x` is an isomorphism
of Lie algebras over `R⸨t⸩` from the tangent vectors of `G` with values in `R⸨t⸩` onto the loops
over `R[ε]` that are the identity modulo `ε`. -/
noncomputable def derivationLieEquivLoopTangentKer :
    Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩) ≃ₗ⁅R⸨X⸩⁆ Additive (loopTangentKer k H R) :=
  (((MulEquiv.toAdditiveRight (derivationMulEquivLoopTangentKer k H R)).symm.linearEquiv
    R⸨X⸩).lieEquiv R⸨X⸩).symm

/-- The isomorphism of Lie algebras is `derivationMulEquivLoopTangentKer`, written additively. -/
@[simp]
theorem toMul_derivationLieEquivLoopTangentKer_apply
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    (derivationLieEquivLoopTangentKer k H R x).toMul =
      derivationMulEquivLoopTangentKer k H R (.ofAdd x) :=
  (rfl)

/-- The inverse isomorphism of Lie algebras is the inverse of `derivationMulEquivLoopTangentKer`,
written additively. -/
@[simp]
theorem derivationLieEquivLoopTangentKer_symm_apply (g : Additive (loopTangentKer k H R)) :
    (derivationLieEquivLoopTangentKer k H R).symm g =
      ((derivationMulEquivLoopTangentKer k H R).symm g.toMul).toAdd :=
  (rfl)

private theorem exists_derivationLieEquivLoopTangentKer_eq (g : Additive (loopTangentKer k H R)) :
    ∃ x, derivationLieEquivLoopTangentKer k H R x = g :=
  ⟨_, LieEquiv.apply_symm_apply _ g⟩

/-- **The scalar action on loops**: a Laurent series `f` multiplies the coefficientwise
infinitesimal parts of the values of a loop that is the identity modulo `ε`. -/
@[simp]
theorem map_sndHom_smul_loopTangentKer (f : R⸨X⸩) (g : Additive (loopTangentKer k H R)) (h : H) :
    ((f • g).toMul.val.ofConv h).map ((sndHom R R).restrictScalars k) =
      f * (g.toMul.val.ofConv h).map ((sndHom R R).restrictScalars k) := by
  obtain ⟨x, rfl⟩ := exists_derivationLieEquivLoopTangentKer_eq g
  simp only [← map_smul, toMul_derivationLieEquivLoopTangentKer_apply,
    map_sndHom_derivationMulEquivLoopTangentKer_apply_ofConv, toAdd_ofAdd,
    algEquivSelf_derivation_smul_apply]

/-- A homomorphism `χ : R[ε] →ₐ[k] S`, applied to the coefficients, carries the loop `1 + ε x` to
the image of the point `1 + ε x` of `G(R⸨t⸩[ε])` under the map `R⸨t⸩[ε] → S⸨t⸩` given by `χ`. -/
private theorem mapValue_mapAlgHom_derivationMulEquivLoopTangentKer {S : Type*} [CommRing S]
    [Algebra k S] (χ : R[ε] →ₐ[k] S)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) χ)
        (derivationMulEquivLoopTangentKer k H R (.ofAdd x) : WithConv (H →ₐ[k] R[ε]⸨X⸩)) =
      AlgHom.mapValue ((HahnSeries.mapAlgHom (Γ := ℤ) χ).comp
        (HahnSeries.dualNumberEquiv k).symm.toAlgHom) x.dualNumberPoint := by
  rw [coe_derivationMulEquivLoopTangentKer_apply, toAdd_ofAdd, AlgHom.mapValue_mapValue]

/-- **The bracket of `Lie(LG)` is a commutator of loops.** Let `χ`, `ψ` and `ω` be homomorphisms
from `R[ε]` to a commutative algebra `S` that agree on `R`, with `ω ε = χ ε * ψ ε`. Then for `g` and
`h` in `Lie(LG)(R)` the commutator in `LG(S)` of the images of `g` under `χ` and of `h` under `ψ` is
the image of `⁅g, h⁆` under `ω`. -/
theorem commutatorElement_mapValue_loopTangentKer {S : Type*} [CommRing S] [Algebra k S]
    {χ ψ ω : R[ε] →ₐ[k] S} (hψ : ψ.comp (inlAlgHom k R R) = χ.comp (inlAlgHom k R R))
    (hω : ω.comp (inlAlgHom k R R) = χ.comp (inlAlgHom k R R)) (hε : ω ε = χ ε * ψ ε)
    (g h : Additive (loopTangentKer k H R)) :
    ⁅AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) χ) g.toMul.val,
        AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) ψ) h.toMul.val⁆ =
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) ω) ⁅g, h⁆.toMul.val := by
  obtain ⟨x, rfl⟩ := exists_derivationLieEquivLoopTangentKer_eq g
  obtain ⟨y, rfl⟩ := exists_derivationLieEquivLoopTangentKer_eq h
  -- On constants the map `R⸨t⸩[ε] → S⸨t⸩` given by `φ` is the restriction of `φ` to `R`.
  have hinl (φ : R[ε] →ₐ[k] S) :
      ((HahnSeries.mapAlgHom (Γ := ℤ) φ).comp (HahnSeries.dualNumberEquiv k).symm.toAlgHom).comp
        (inlAlgHom k R⸨X⸩ R⸨X⸩) = HahnSeries.mapAlgHom (φ.comp (inlAlgHom k R R)) := by
    rw [AlgHom.comp_assoc, HahnSeries.dualNumberEquiv_symm_comp_inlAlgHom,
      ← HahnSeries.mapAlgHom_comp]
  rw [← LieEquiv.map_lie]
  simp only [toMul_derivationLieEquivLoopTangentKer_apply,
    mapValue_mapAlgHom_derivationMulEquivLoopTangentKer]
  refine Derivation.commutatorElement_mapValue_dualNumberPoint ?_ ?_ ?_ x y
  · rw [hinl, hinl, hψ]
  · rw [hinl, hinl, hω]
  · simp [hε, HahnSeries.single_mul_single]

/-- **The bracket of `Lie(LG)` in second-order dual numbers.** In `LG(R[ε][ε])`, with `ε₁ = inl ε`
and `ε₂ = ε`, the commutator of `g` read in `ε₁` and `h` read in `ε₂` is `⁅g, h⁆` read in
`ε₁ ε₂`. -/
theorem commutatorElement_loopTangentKer (g h : Additive (loopTangentKer k H R)) :
    ⁅AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R[ε] R[ε])) g.toMul.val,
        AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R).dualNumberMap)
          h.toMul.val⁆ =
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (epsMulEpsAlgHom k R))
        ⁅g, h⁆.toMul.val :=
  commutatorElement_mapValue_loopTangentKer ((inlAlgHom k R R).dualNumberMap_comp_inlAlgHom)
    (epsMulEpsAlgHom_comp_inlAlgHom k R) (by simp) g h

/-- **Commutators of loops characterize the bracket of `Lie(LG)`**: `l = ⁅g, h⁆` exactly when `l`,
read in `ε₁ ε₂`, is the commutator in `LG(R[ε][ε])` of `g` read in `ε₁` and `h` read in `ε₂`. -/
theorem eq_lie_iff_commutatorElement_loopTangentKer {g h l : Additive (loopTangentKer k H R)} :
    l = ⁅g, h⁆ ↔
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (epsMulEpsAlgHom k R))
          l.toMul.val =
        ⁅AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R[ε] R[ε])) g.toMul.val,
          AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R).dualNumberMap)
            h.toMul.val⁆ := by
  rw [commutatorElement_loopTangentKer, (AlgHom.mapValue_injective
    (HahnSeries.mapAlgHom_injective (epsMulEpsAlgHom_injective k R))).eq_iff,
    Subtype.val_injective.eq_iff, Additive.toMul.injective.eq_iff]

/-! ### Functoriality -/

section Coefficients

variable {S T : Type*} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

variable (H) in
/-- **Change of coefficients on `Lie(LG)`.** A `k`-algebra map `f : R →ₐ[k] S` induces a map
`Lie(LG)(R) → Lie(LG)(S)`, semilinear over the map `R⸨t⸩ → S⸨t⸩` given by `f`: it is the restriction
of the map `LG(f[ε])` on loops (`coe_toMul_loopTangentKerMap_apply`). -/
noncomputable def loopTangentKerMap (f : R →ₐ[k] S) :
    Additive (loopTangentKer k H R) →ₛₗ[HahnSeries.mapRingHom (Γ := ℤ) (f : R →+* S)]
      Additive (loopTangentKer k H S) where
  toFun g := derivationLieEquivLoopTangentKer k H S (Derivation.mapValue (HahnSeries.mapAlgHom f)
    ((derivationLieEquivLoopTangentKer k H R).symm g))
  map_add' g h := by simp only [map_add]
  map_smul' a g := by
    rw [map_smul, Derivation.mapValue_smul, map_smul, ← HahnSeries.coe_mapAlgHom, RingHom.coe_coe]

/-- Change of coefficients carries the loop `1 + ε x` to `1 + ε (f ∘ x)`. -/
@[simp]
theorem loopTangentKerMap_derivationLieEquivLoopTangentKer (f : R →ₐ[k] S)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    loopTangentKerMap H f (derivationLieEquivLoopTangentKer k H R x) =
      derivationLieEquivLoopTangentKer k H S (Derivation.mapValue (HahnSeries.mapAlgHom f) x) :=
  congrArg (fun y ↦ derivationLieEquivLoopTangentKer k H S
    (Derivation.mapValue (HahnSeries.mapAlgHom f) y)) (LieEquiv.symm_apply_apply _ x)

/-- On loops, change of coefficients applies `f` to both parts of the dual numbers. -/
theorem coe_toMul_loopTangentKerMap_apply (f : R →ₐ[k] S) (g : Additive (loopTangentKer k H R)) :
    ((loopTangentKerMap H f g).toMul : WithConv (H →ₐ[k] S[ε]⸨X⸩)) =
      AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) f.dualNumberMap) g.toMul.val := by
  obtain ⟨x, rfl⟩ := exists_derivationLieEquivLoopTangentKer_eq g
  rw [loopTangentKerMap_derivationLieEquivLoopTangentKer,
    toMul_derivationLieEquivLoopTangentKer_apply, toMul_derivationLieEquivLoopTangentKer_apply,
    mapValue_mapAlgHom_dualNumberMap_derivationMulEquivLoopTangentKer, toAdd_ofAdd]

/-- Change of coefficients preserves the bracket of `Lie(LG)`. -/
@[simp]
theorem loopTangentKerMap_lie (f : R →ₐ[k] S) (g h : Additive (loopTangentKer k H R)) :
    loopTangentKerMap H f ⁅g, h⁆ = ⁅loopTangentKerMap H f g, loopTangentKerMap H f h⁆ := by
  obtain ⟨x, rfl⟩ := exists_derivationLieEquivLoopTangentKer_eq g
  obtain ⟨y, rfl⟩ := exists_derivationLieEquivLoopTangentKer_eq h
  simp only [← LieEquiv.map_lie, loopTangentKerMap_derivationLieEquivLoopTangentKer,
    Derivation.mapValue_lie]

/-- Change of coefficients along the identity is the identity. -/
@[simp]
theorem loopTangentKerMap_id (g : Additive (loopTangentKer k H R)) :
    loopTangentKerMap H (AlgHom.id k R) g = g :=
  Additive.toMul.injective <| Subtype.ext <| by
    rw [coe_toMul_loopTangentKerMap_apply, AlgHom.dualNumberMap_id, HahnSeries.mapAlgHom_id,
      AlgHom.mapValue_id, MonoidHom.id_apply]

/-- Change of coefficients is compatible with composition. -/
@[simp]
theorem loopTangentKerMap_loopTangentKerMap (f : R →ₐ[k] S) (f' : S →ₐ[k] T)
    (g : Additive (loopTangentKer k H R)) :
    loopTangentKerMap H f' (loopTangentKerMap H f g) = loopTangentKerMap H (f'.comp f) g :=
  Additive.toMul.injective <| Subtype.ext <| by
    rw [coe_toMul_loopTangentKerMap_apply, coe_toMul_loopTangentKerMap_apply,
      coe_toMul_loopTangentKerMap_apply, AlgHom.mapValue_mapValue, AlgHom.dualNumberMap_comp,
      HahnSeries.mapAlgHom_comp]

end Coefficients

section Homomorphisms

variable {H' : Type*} [CommRing H'] [_root_.HopfAlgebra k H']

variable (R) in
/-- **The differential of a homomorphism of loop groups.** The homomorphism of loop groups given by
a bialgebra morphism `φ : H' →ₐc[k] H` restricts to a homomorphism of Lie algebras over `R⸨t⸩`
(`coe_toMul_loopTangentKerMapDomain_apply`). -/
noncomputable def loopTangentKerMapDomain (φ : H' →ₐc[k] H) :
    Additive (loopTangentKer k H R) →ₗ⁅R⸨X⸩⁆ Additive (loopTangentKer k H' R) :=
  (derivationLieEquivLoopTangentKer k H' R).toLieHom.comp
    ((derivationCompLieHom φ).comp (derivationLieEquivLoopTangentKer k H R).symm.toLieHom)

/-- The differential of the homomorphism of loop groups given by `φ` carries the loop `1 + ε x` to
`1 + ε dφ(x)`, for the differential `dφ` of the homomorphism of groups. -/
@[simp]
theorem loopTangentKerMapDomain_derivationLieEquivLoopTangentKer (φ : H' →ₐc[k] H)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    loopTangentKerMapDomain R φ (derivationLieEquivLoopTangentKer k H R x) =
      derivationLieEquivLoopTangentKer k H' R (derivationComp φ x) := by
  rw [loopTangentKerMapDomain]
  simp

/-- On loops, the differential is the homomorphism of loop groups itself. -/
theorem coe_toMul_loopTangentKerMapDomain_apply (φ : H' →ₐc[k] H)
    (g : Additive (loopTangentKer k H R)) :
    ((loopTangentKerMapDomain R φ g).toMul : WithConv (H' →ₐ[k] R[ε]⸨X⸩)) =
      BialgHom.mapDomain φ g.toMul.val := by
  obtain ⟨x, rfl⟩ := exists_derivationLieEquivLoopTangentKer_eq g
  rw [loopTangentKerMapDomain_derivationLieEquivLoopTangentKer,
    toMul_derivationLieEquivLoopTangentKer_apply, toMul_derivationLieEquivLoopTangentKer_apply,
    mapDomain_derivationMulEquivLoopTangentKer, toAdd_ofAdd]

/-- The differential of the identity is the identity. -/
@[simp]
theorem loopTangentKerMapDomain_id :
    loopTangentKerMapDomain R (BialgHom.id k H) = LieHom.id :=
  LieHom.ext fun g ↦ Additive.toMul.injective <| Subtype.ext <| by
    rw [coe_toMul_loopTangentKerMapDomain_apply, BialgHom.mapDomain_id, MonoidHom.id_apply,
      LieHom.id_apply]

/-- **The chain rule**: the differential of a composite is the composite of the differentials. -/
@[simp]
theorem loopTangentKerMapDomain_comp {H'' : Type*} [CommRing H''] [_root_.HopfAlgebra k H'']
    (φ : H' →ₐc[k] H) (φ' : H'' →ₐc[k] H') :
    loopTangentKerMapDomain R (φ.comp φ') =
      (loopTangentKerMapDomain R φ').comp (loopTangentKerMapDomain R φ) :=
  LieHom.ext fun g ↦ Additive.toMul.injective <| Subtype.ext <| by
    rw [LieHom.comp_apply, coe_toMul_loopTangentKerMapDomain_apply,
      coe_toMul_loopTangentKerMapDomain_apply, coe_toMul_loopTangentKerMapDomain_apply,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply]

end Homomorphisms

/-! ### The Lie algebra as `𝔤⸨t⸩` -/

section CotangentDual

variable (k H R)
variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]

/-- **`Lie(LG) = 𝔤⸨t⸩`.** When the augmentation cotangent space of `H` is finite projective, with
dual `𝔤 = Lie(G)`, the tensor `f ⊗ ξ ∈ R⸨t⸩ ⊗[k] 𝔤` is the loop `1 + ε f ξ` over `R[ε]`, and this
is an isomorphism of Lie algebras over `R⸨t⸩` from `R⸨t⸩ ⊗[k] 𝔤`, with the coefficientwise bracket
`⁅f ⊗ ξ, f' ⊗ ξ'⁆ = f f' ⊗ ⁅ξ, ξ'⁆`, onto the Lie algebra of the loop group. -/
noncomputable def tensorLieEquivLoopTangentKer :
    R⸨X⸩ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H) ≃ₗ⁅R⸨X⸩⁆
      Additive (loopTangentKer k H R) :=
  Derivation.tangentScalarExtensionLieEquiv.trans (derivationLieEquivLoopTangentKer k H R)

variable {k H R}

/-- The loop of a tensor `z` is the loop of the tangent vector `z` defines. -/
theorem tensorLieEquivLoopTangentKer_apply
    (z : R⸨X⸩ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :
    tensorLieEquivLoopTangentKer k H R z =
      derivationLieEquivLoopTangentKer k H R (Derivation.tangentScalarExtensionEquiv z) := by
  rw [tensorLieEquivLoopTangentKer, LieEquiv.trans_apply,
    Derivation.tangentScalarExtensionLieEquiv_apply]

/-- **The bracket of `Lie(LG)` is coefficientwise**: the bracket of the loops of `f ⊗ ξ` and
`f' ⊗ ξ'` is the loop of `f f' ⊗ ⁅ξ, ξ'⁆`. -/
theorem lie_tensorLieEquivLoopTangentKer_tmul (f f' : R⸨X⸩)
    (ξ ξ' : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    ⁅tensorLieEquivLoopTangentKer k H R (f ⊗ₜ ξ), tensorLieEquivLoopTangentKer k H R (f' ⊗ₜ ξ')⁆ =
      tensorLieEquivLoopTangentKer k H R ((f * f') ⊗ₜ ⁅ξ, ξ'⁆) := by
  rw [← LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul]

/-- The tensor `f ⊗ ξ` is the loop whose values have infinitesimal part `f ξ`: the value at `h`
has the coefficientwise infinitesimal part `f * ξ (dh)`, where `dh` is the cotangent class of
`h`. -/
@[simp]
theorem map_sndHom_tensorLieEquivLoopTangentKer_tmul (f : R⸨X⸩)
    (ξ : Module.Dual k (Bialgebra.CotangentSpace k H)) (h : H) :
    ((tensorLieEquivLoopTangentKer k H R (f ⊗ₜ ξ)).toMul.val.ofConv h).map
        ((sndHom R R).restrictScalars k) =
      f * algebraMap k R⸨X⸩ (ξ (Bialgebra.cotangentMap k H h)) := by
  rw [tensorLieEquivLoopTangentKer_apply, toMul_derivationLieEquivLoopTangentKer_apply,
    map_sndHom_derivationMulEquivLoopTangentKer_apply_ofConv, toAdd_ofAdd,
    Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply]

end CotangentDual

end TauCeti.HopfAlgebra
