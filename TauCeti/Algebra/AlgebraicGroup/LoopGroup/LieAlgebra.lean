/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.HahnSeries.DualNumber

/-!
# The Lie algebra of the formal loop group

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`, and `LG(R) = G(R⸨t⸩)` its formal loop group. The Lie algebra of `LG` at a commutative
`k`-algebra `R` is computed by dual-number points: it is the kernel `loopTangentKer k H R` of the
reduction `LG(R[ε]) → LG(R)` along `ε ↦ 0`, the loops over `R[ε]` that are the identity modulo
`ε`.

Laurent series over `R[ε]` are dual numbers over `R⸨t⸩` (`HahnSeries.dualNumberAlgEquiv`), so
`LG(R[ε]) = G(R⸨t⸩[ε])`, and the points of `G(R⸨t⸩[ε])` over the identity are the points
`1 + ε x` of the tangent vectors `x` of `G` with values in `R⸨t⸩`
(`Derivation.mem_ker_mapValue_fstHom_iff`). Hence `derivationMulEquivLoopTangentKer k H R`
identifies `Lie(LG)(R)` with `Lie(G)(R⸨t⸩)`, the derivations of `H` at the counit with values in
`R⸨t⸩`, products of loops corresponding to sums of tangent vectors. This is the tangent space in
which connections `d + A dt` on the punctured formal disc take their values. The identification
is natural in `R` (`mapValue_mapAlgHom_dualNumberMap_derivationMulEquivLoopTangentKer`), and a
homomorphism of groups acts on these loops by its differential
(`mapDomain_derivationMulEquivLoopTangentKer`).

The kernel is a group, not a Lie algebra: the bracket is second-order data. Through this
identification the bracket of `Lie(LG)(R)` is the convolution bracket of the tangent vectors
`Lie(G)(R⸨t⸩)` (`Derivation.instLieRingCounitAlgebra`). When the augmentation cotangent space of
`H` is finite projective over `k`, so that `𝔤 = Lie(G)` is its dual,
`tensorAddEquivLoopTangentKer k H R` writes `Lie(LG)(R) = R⸨t⸩ ⊗[k] 𝔤 = 𝔤⸨t⸩`: the tensor
`f ⊗ ξ` is the loop `1 + ε f ξ`. Under this identification the convolution bracket is the
coefficientwise bracket `[f ⊗ ξ, f' ⊗ ξ'] = f f' ⊗ [ξ, ξ']`
(`Derivation.tangentScalarExtensionLieEquiv`).

Nothing here needs `k` to be a field or `R` to be reduced. The identification of Laurent series
over `R[ε]` with dual numbers over `R⸨t⸩` uses that `R[ε]` is free of rank two over `R`; Laurent
series over an `R`-algebra that is not finite free do not commute with the tensor product in this
way.

## Main definitions

* `TauCeti.HopfAlgebra.loopTangentKer k H R`: the kernel of `LG(R[ε]) → LG(R)`.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer k H R`: the tangent vectors of `G` with
  values in `R⸨t⸩` are the kernel `loopTangentKer k H R`, by `x ↦ 1 + ε x`.
* `TauCeti.HopfAlgebra.tensorAddEquivLoopTangentKer k H R`: for finite projective cotangent space,
  `R⸨t⸩ ⊗[k] 𝔤` is the kernel `loopTangentKer k H R`.

## Main results

* `TauCeti.HopfAlgebra.mem_loopTangentKer_iff`: a loop over `R[ε]` lies in the kernel exactly when
  its coefficientwise classical part is the identity loop.
* `TauCeti.HopfAlgebra.coeff_derivationMulEquivLoopTangentKer_apply_ofConv`: the coefficients of
  `1 + ε x`.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer_symm_apply`: the tangent vector of a loop
  in the kernel is the coefficientwise infinitesimal part of its values.
* `TauCeti.HopfAlgebra.mapValue_mapAlgHom_dualNumberMap_derivationMulEquivLoopTangentKer`:
  naturality in `R`.
* `TauCeti.HopfAlgebra.mapDomain_derivationMulEquivLoopTangentKer`: a homomorphism of groups acts
  on the Lie algebra of the loop group by its differential.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1: the loop group and its Lie algebra `𝔤⸨t⸩`.
* J. S. Milne, *Algebraic Groups* (2017), §10.a: the Lie algebra as the kernel of `G(R[ε]) → G(R)`.
-/

public section

open CategoryTheory WithConv TrivSqZeroExt
open scoped LaurentSeries DualNumber TensorProduct

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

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
  (rfl)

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
  toFun x := AlgHom.mapValue (HahnSeries.dualNumberAlgEquiv k).symm.toAlgHom
    x.toAdd.dualNumberPoint
  map_one' := by rw [toAdd_one, Derivation.dualNumberPoint_zero, map_one]
  map_mul' x y := by rw [toAdd_mul, Derivation.dualNumberPoint_add, map_mul]

private theorem loopTangentHom_apply
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) :
    loopTangentHom k H R x =
      AlgHom.mapValue (HahnSeries.dualNumberAlgEquiv k).symm.toAlgHom x.toAdd.dualNumberPoint :=
  (rfl)

private theorem loopTangentHom_mem
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))) :
    loopTangentHom k H R x ∈ loopTangentKer k H R := by
  rw [mem_loopTangentKer_iff, loopTangentHom_apply, ← MonoidHom.comp_apply,
    ← AlgHom.mapValue_comp, HahnSeries.mapAlgHom_fstHom_comp_dualNumberAlgEquiv_symm]
  exact Derivation.mapValue_fstHom_dualNumberPoint _

private theorem loopTangentHom_injective : Function.Injective (loopTangentHom k H R) := by
  intro x y hxy
  rw [loopTangentHom_apply, loopTangentHom_apply] at hxy
  exact Multiplicative.toAdd.injective <| Derivation.dualNumberPoint_injective <|
    AlgHom.mapValue_injective (HahnSeries.dualNumberAlgEquiv k).symm.injective hxy

private theorem exists_loopTangentHom_eq {g : WithConv (H →ₐ[k] R[ε]⸨X⸩)}
    (hg : g ∈ loopTangentKer k H R) : ∃ x, loopTangentHom k H R x = g := by
  -- The point of `G(R⸨t⸩[ε])` read off from `g` lies over the identity, so it is some `1 + ε x`.
  have hg' : AlgHom.mapValue (HahnSeries.dualNumberAlgEquiv k).toAlgHom g ∈
      (AlgHom.mapValue (H := H) (fstHom k R⸨X⸩ R⸨X⸩)).ker := by
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp,
      HahnSeries.fstHom_comp_dualNumberAlgEquiv]
    exact mem_loopTangentKer_iff.1 hg
  obtain ⟨x, hx⟩ := Derivation.mem_ker_mapValue_fstHom_iff.1 hg'
  refine ⟨.ofAdd x, ?_⟩
  rw [loopTangentHom_apply, toAdd_ofAdd, hx, ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp,
    AlgEquiv.symm_comp, AlgHom.mapValue_id, MonoidHom.id_apply]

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
      AlgHom.mapValue (HahnSeries.dualNumberAlgEquiv k).symm.toAlgHom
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
  rw [coe_derivationMulEquivLoopTangentKer_apply, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, HahnSeries.coeff_dualNumberAlgEquiv_symm,
    Derivation.dualNumberPoint_apply]
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **The tangent vector of a loop in the kernel** is the coefficientwise infinitesimal part of
its values. -/
@[simp]
theorem derivationMulEquivLoopTangentKer_symm_apply (g : loopTangentKer k H R) (h : H) :
    ((derivationMulEquivLoopTangentKer k H R).symm g).toAdd h =
      (Bialgebra.CounitAlgebra.algEquivSelf k H R⸨X⸩).symm
        ((g.val.ofConv h).map ((sndHom R R).restrictScalars k)) := by
  obtain ⟨x, rfl⟩ := (derivationMulEquivLoopTangentKer k H R).surjective g
  rw [MulEquiv.symm_apply_apply, AlgEquiv.eq_symm_apply]
  ext n
  rw [HahnSeries.map_coeff, coeff_derivationMulEquivLoopTangentKer_apply_ofConv]
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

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
  rw [coe_derivationMulEquivLoopTangentKer_apply, coe_derivationMulEquivLoopTangentKer_apply,
    toAdd_ofAdd,
    ← Derivation.mapValue_dualNumberMap_dualNumberPoint, ← MonoidHom.comp_apply,
    ← AlgHom.mapValue_comp, ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp]
  exact congrArg (AlgHom.mapValue · _) <| AlgHom.ext fun y ↦
    HahnSeries.mapAlgHom_dualNumberMap_dualNumberAlgEquiv_symm k f y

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

section CotangentDual

variable (k H R)
variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]

/-- **`Lie(LG) = 𝔤⸨t⸩`.** When the augmentation cotangent space of `H` is finite projective, with
dual `𝔤 = Lie(G)`, the tensor `f ⊗ ξ ∈ R⸨t⸩ ⊗[k] 𝔤` is the loop `1 + ε f ξ` over `R[ε]`, and
this identifies `R⸨t⸩ ⊗[k] 𝔤` with the kernel of `LG(R[ε]) → LG(R)`. -/
noncomputable def tensorAddEquivLoopTangentKer :
    R⸨X⸩ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H) ≃+ Additive (loopTangentKer k H R) :=
  (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := R⸨X⸩)).toAddEquiv.trans
    (MulEquiv.toAdditiveRight (derivationMulEquivLoopTangentKer k H R))

variable {k H R}

/-- The loop of a tensor `z` is the loop of the tangent vector `z` defines. -/
theorem tensorAddEquivLoopTangentKer_apply_toMul
    (z : R⸨X⸩ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :
    (tensorAddEquivLoopTangentKer k H R z).toMul =
      derivationMulEquivLoopTangentKer k H R (.ofAdd (Derivation.tangentScalarExtensionEquiv z)) :=
  (rfl)

/-- The tensor `f ⊗ ξ` is the loop whose values have infinitesimal part `f ξ`: the value at `h`
has the coefficientwise infinitesimal part `f * ξ (dh)`, where `dh` is the cotangent class of
`h`. -/
@[simp]
theorem map_sndHom_tensorAddEquivLoopTangentKer_tmul (f : R⸨X⸩)
    (ξ : Module.Dual k (Bialgebra.CotangentSpace k H)) (h : H) :
    ((tensorAddEquivLoopTangentKer k H R (f ⊗ₜ ξ)).toMul.val.ofConv h).map
        ((sndHom R R).restrictScalars k) =
      f * algebraMap k R⸨X⸩ (ξ (Bialgebra.cotangentMap k H h)) := by
  -- The infinitesimal part is the value at `h` of the tangent vector that `f ⊗ ξ` defines.
  have h' := derivationMulEquivLoopTangentKer_symm_apply
    (tensorAddEquivLoopTangentKer k H R (f ⊗ₜ ξ)).toMul h
  rw [tensorAddEquivLoopTangentKer_apply_toMul, MulEquiv.symm_apply_apply, toAdd_ofAdd,
    AlgEquiv.eq_symm_apply, Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply] at h'
  rw [tensorAddEquivLoopTangentKer_apply_toMul, ← h']

end CotangentDual

end TauCeti.HopfAlgebra
