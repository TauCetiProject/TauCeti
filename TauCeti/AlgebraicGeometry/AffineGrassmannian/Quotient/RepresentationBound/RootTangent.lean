/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RootCurve
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Basic
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Representation

/-!
# Root tangent vectors of the loop Grassmannian at `t^lam`

Let `G = Spec H` be an affine group over `k`, let `T` be a split maximal torus with root datum `P`
and root groups `x_i`, and let `lam` be a coweight. For a tangent vector `ξ` in the root space of
`α_i` and a Laurent series `f` over a `k`-algebra `R`, the loop `(1 + ε f ξ) t^lam` over `R[ε]`
defines a deformation of the point `t^lam` of the loop Grassmannian. It is trivial if all exponents
of `f` are at least `⟨α_i, lam⟩`. This file proves two results on these deformations.

* *Closed subfunctors which contain orbits.* Let `Z` be a closed subfunctor which contains the
  orbits of `t^ν` for dominant `ν ≤ μ`, and let `lam` lie in the saturated set of `μ`. Then `Z`
  contains the deformation if the exponents of `f` are at least `⟨α_i, lam⟩ - k_{α_i}`, where
  `k_{α_i}` is the largest `n` for which `lam - n α_i^∨` lies in the saturated set of `μ`. Indeed
  the deformation is the class of `t^lam x_i(ε t^(-⟨α_i, lam⟩) f)`, up to a scalar, and `Z` contains
  the classes of `t^lam x_i(a)` for all series `a` with exponents at least `-k_{α_i}`
  (`TauCeti.SplitMaximalTorus.RootGroups.loopGrassmannianClass_loopPoint_mul_rootPoints_mem`).
* *Representation bounds.* A bound on a representation `V` can be differentiated. If `ξ v ≠ 0` for a
  vector `v` of weight `x`, then the bound `t^d` for the inverse loops on `V` implies that the
  exponents of `f` are at least `d + ⟨α_i + x, lam⟩`. If `|⟨y, α_i^∨⟩| ≤ 1` for all weights `y` of
  `V`, this applies to all weights `x` of `V` with `⟨x, α_i^∨⟩ = -1`. There is no condition on the
  characteristic of the field `k`.

The condition on the weights of `V` holds for the module `∇(ω)` of a minuscule weight `ω`
(`BialgHom.isMinuscule_of_weightSpace_oppositeParabolicInduced_ne_bot`), which appears in
the Finkelberg–Mirković bound. That `∇(ω)` is not zero is not proved here, and there is no statement
on the tangent vectors of the Finkelberg–Mirković bound.

## Main results

In the namespace `TauCeti.HopfAlgebra`:

* `smul_mem_lattice_of_loopGrassmannianDeformation_mem_representationBound` and
  `mem_lattice_of_loopGrassmannianDeformation_mem_representationBound`: differentiating a bound on a
  representation.

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `loopGrassmannianDeformation_mem_of_mem_lattice`: the root tangent vectors of closed subfunctors
  which contain orbits.
* `mem_lattice_of_loopGrassmannianDeformation_mem_representationBound`: the bound on root tangent
  vectors from a representation with short root strings.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Theorem 4.2.3, Proposition 4.2.10 and
  Proposition 4.2.13.
-/

public section

open CategoryTheory Opposite WithConv TrivSqZeroExt Derivation RootPairing TauCeti.Cocharacter
  TauCeti.Comodule TauCeti.DiagonalizableGroup TauCeti.FunctorOfPoints TauCeti.LaurentSeries
open scoped DualNumber LaurentSeries PowerSeries TensorProduct

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

universe u v w

/-! ### Deformations in a representation bound -/

namespace HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {V : Type w} [AddCommGroup V] [Module k V] [Comodule k H V]
  {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ} {α : X}
  {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  {R : Type u} [CommRing R] [Algebra k R]

/-- The inverse of the loop `(1 + ε f ξ) t^ψ`, for `ξ` of weight `α`, is
`(1 - ε t^(-⟨α, ψ⟩) f ξ) t^(-ψ)`. -/
private theorem inv_derivationMulEquivLoopTangentKer_mul_loopPoint
    (hξ : ξ ∈ adjointWeightSpace π α) (f : R⸨X⸩) :
    ((derivationMulEquivLoopTangentKer k H R
        (.ofAdd (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)))).val *
          loopPoint R[ε] (π.cocharacter ψ))⁻¹ =
      (derivationMulEquivLoopTangentKer k H R (.ofAdd (tangentScalarExtensionEquiv
        ((-f * HahnSeries.single (-pairing α ψ) 1) ⊗ₜ[k] ξ)))).val *
          loopPoint R[ε] (π.cocharacter ψ⁻¹) := by
  have hψ : (loopPoint R[ε] (π.cocharacter ψ))⁻¹ = loopPoint R[ε] (π.cocharacter ψ⁻¹) := by
    simpa only [BialgHom.cocharacterLoopHom_apply] using
      (map_inv (BialgHom.cocharacterLoopHom R[ε] π) ψ).symm
  have hrev (g h : WithConv (H →ₐ[k] R[ε]⸨X⸩)) : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
  rw [hrev, hψ, ← Subgroup.coe_inv, ← map_inv, ← ofAdd_neg, ← mapValue_loopPoint (inlAlgHom k R R),
    mapValue_mapAlgHom_inlAlgHom_mul_derivationMulEquivLoopTangentKer, ← map_neg,
    ← TensorProduct.neg_tmul, adDerivation_loopPoint_tmul_of_mem_adjointWeightSpace π _ _ hξ,
    pairing_inv_right]

/-- **Differentiating a representation bound.** Let `V` be a representation of `G`, let
`ξ ∈ 𝔤_α` be a tangent vector of weight `α` for `D(X) → G`, and let `v ∈ V` have weight `x`. If the
deformation `(1 + ε f ξ) t^ψ` of `t^ψ` satisfies the bounds `a` and `b` on `V`, then `φ(ξ v) f ∈
t^(b + ⟨αx, ψ⟩) R⟦t⟧` for every linear functional `φ` on `V`. This is the condition on the matrix
coefficient of `φ` and `v` for the inverse loop. -/
theorem smul_mem_lattice_of_loopGrassmannianDeformation_mem_representationBound
    {a b : ℤ} (hξ : ξ ∈ adjointWeightSpace π α) {x : X} {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) (φ : Module.Dual k V) {f : R⸨X⸩}
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (representationBound k H V a b).obj (op (op (.of k R[ε])))) :
    φ (differential (cotangentLinearEquiv ξ) v) • f ∈ lattice k R (b + pairing (α * x) ψ) := by
  rw [loopGrassmannianDeformation_loopGrassmannianClass, mapValue_loopPoint] at h
  have h := mem_representationBoundedLoops_iff.mp (mem_representationBound_iff.mp h _
    (AlgHom.id k _) _ (loopGrassmannianMapValue_id _)).2 φ v
  rw [inv_derivationMulEquivLoopTangentKer_mul_loopPoint hξ,
    mul_loopPoint_apply_matrixCoefficient_of_mem_weightSpace hv, mem_lattice_iff] at h
  refine mem_lattice_iff.mpr fun n hn ↦ ?_
  -- Take the infinitesimal part of a coefficient.
  have hn := congrArg TrivSqZeroExt.snd (h (n - pairing (α * x) ψ) (by omega))
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_derivationMulEquivLoopTangentKer_apply_ofConv,
    snd_add, snd_inl, snd_inr, zero_add, snd_zero, toAdd_ofAdd,
    algEquivSelf_tangentScalarExtensionEquiv_tmul_apply] at hn
  have hd : ξ (Bialgebra.cotangentMap k H (matrixCoefficient φ v)) =
      φ (differential (cotangentLinearEquiv ξ) v) := by
    have := algEquivSelf_tangentScalarExtensionEquiv_tmul_apply (B := k) 1 ξ (matrixCoefficient φ v)
    rw [tangentScalarExtensionEquiv_one_tmul_self, Derivation.apply_matrixCoefficient,
      one_mul] at this
    exact this.symm
  rw [hd, mul_right_comm, mul_comm (-f * _), HahnSeries.coeff_single_mul, one_mul, neg_mul,
    HahnSeries.coeff_neg, neg_eq_zero, mul_comm, ← Algebra.smul_def] at hn
  rw [← hn]
  congr 1
  rw [pairing_mul_left, pairing_inv_right]
  ring

/-- **A representation bound on the exponents of root tangent vectors.** Let `k` be a field, `V` a
representation of `G`, and `ξ ∈ 𝔤_α` a tangent vector of weight `α` for `D(X) → G`. Suppose that
`ξ v ≠ 0` for a vector `v` of weight `x`. If the deformation `(1 + ε f ξ) t^ψ` of `t^ψ` satisfies
the bounds `a` and `b` on `V`, then `f ∈ t^(b + ⟨αx, ψ⟩) R⟦t⟧`. -/
theorem mem_lattice_of_loopGrassmannianDeformation_mem_representationBound {k : Type u} [Field k]
    {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {V : Type w} [AddCommGroup V] [Module k V]
    [Comodule k H V] {π : H →ₐc[k] MonoidAlgebra k X} {R : Type u} [CommRing R] [Algebra k R]
    {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)} {a b : ℤ}
    (hξ : ξ ∈ adjointWeightSpace π α) {x : X} {v : V} (hv : v ∈ weightSpace V π.toCoalgHom x)
    (hξv : differential (cotangentLinearEquiv ξ) v ≠ 0) {f : R⸨X⸩}
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (representationBound k H V a b).obj (op (op (.of k R[ε])))) :
    f ∈ lattice k R (b + pairing (α * x) ψ) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hξv
  exact (Submodule.smul_mem_iff _ hφ).mp
    (smul_mem_lattice_of_loopGrassmannianDeformation_mem_representationBound hξ hv φ h)

end HopfAlgebra

/-! ### Root tangent vectors at `t^y` -/

namespace SplitMaximalTorus.RootGroups

open _root_.TauCeti.HopfAlgebra

section Lower

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ} {ι : Type v} {Y : Type w}
  [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

include D in
/-- **Closed subfunctors which contain the orbits below `μ` have the tangent vectors of the affine
root curves.** Let `Z` be a closed subfunctor of the loop Grassmannian which contains the orbit of
`t^ν` for all dominant coweights `ν ≤ μ`. Let `y` lie in the saturated set of `μ`, with string
length `k_{α_i}` in the direction `α_i`, and let `ξ` lie in the root space of `α_i`. If all
exponents of the Laurent series `f` over `R` are at least `⟨α_i, y⟩ - k_{α_i}`, then the deformation
`(1 + ε f ξ) t^y` of `t^y` lies in `Z`. -/
theorem loopGrassmannianDeformation_mem_of_mem_lattice {b : P.Base} {μ y : Y} {i : ι}
    {Z : Subfunctor (loopGrassmannian k H).obj} (hZc : IsClosedSubfunctor Z)
    (hZ : ∀ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ →
      positiveLoopOrbit (loopPoint k (T.cocharacter P ν)) ≤ Z)
    (hy : y ∈ P.flip.saturatedSet b.flip μ) {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) {R : Type u} [CommRing R]
    [Algebra k R] {f : R⸨X⸩}
    (hf : f ∈ lattice k R
      (P.toLinearMap (P.root i) y - P.flip.saturatedStringLength b.flip μ y i)) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P y)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈ Z.obj (op (op (.of k R[ε]))) := by
  obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨ξ, hξ⟩
  obtain rfl : (D.rootSpaceEquiv i c : Module.Dual k (Bialgebra.CotangentSpace k H)) = ξ :=
    congrArg Subtype.val hc
  -- The deformation is the class of `t^y x_i(g)` for `g = ε t^(-⟨α_i, y⟩) c f`.
  let g : R[ε]⸨X⸩ := HahnSeries.single (-P.toLinearMap (P.root i) y) 1 *
    (HahnSeries.dualNumberEquiv k).symm (inr (c • f))
  have hg : HahnSeries.single (P.toLinearMap (P.root i) y) 1 * g =
      (HahnSeries.dualNumberEquiv k).symm (inr (c • f)) := by
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [loopGrassmannianDeformation_loopGrassmannianClass, mapValue_loopPoint,
    D.tangentScalarExtensionEquiv_tmul_rootSpaceEquiv, ← D.rootPoints_dualNumberEquiv_symm_inr i,
    ← hg, ← D.loopPoint_mul_rootPoints]
  refine D.loopGrassmannianClass_loopPoint_mul_rootPoints_mem hZ hy le_rfl hZc
    (mem_lattice_iff.mpr fun n hn ↦ ?_)
  have hn := mem_lattice_iff.mp hf (n + P.toLinearMap (P.root i) y) (by omega)
  rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_dualNumberEquiv_symm, sub_neg_eq_add,
    fst_inr, snd_inr, HahnSeries.coeff_zero, HahnSeries.coeff_smul, hn, smul_zero, inl_zero,
    inr_zero, add_zero, mul_zero]

end Lower

/-! ### Root tangent vectors in a representation bound -/

section Upper

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

include D in
/-- **A representation with short root strings bounds the root tangent vectors.** Let `V` be a
representation of `G` over a field such that `|⟨y, α_i^∨⟩| ≤ 1` for all weights `y` of `V`, and let
`x` be a weight of `V` with `⟨x, α_i^∨⟩ = -1`. Let `ξ ≠ 0` lie in the root space of `α_i`. If the
deformation `(1 + ε f ξ) t^lam` of `t^lam` satisfies the bounds `c` and `d` on `V`, then all
exponents of `f` are at least `d + ⟨α_i + x, lam⟩`. The coweight `lam` is arbitrary. -/
theorem mem_lattice_of_loopGrassmannianDeformation_mem_representationBound {V : Type*}
    [AddCommGroup V] [Module k V] [Comodule k H V] {i : ι}
    (hV : ∀ y : ULift.{u} (Fin r) →₀ ℤ,
      weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd y) ≠ ⊥ → |P.coroot' i y| ≤ 1)
    {x : ULift.{u} (Fin r) →₀ ℤ}
    (hx : weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd x) ≠ ⊥) (hxi : P.coroot' i x = -1)
    {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0)
    {R : Type u} [CommRing R] [Algebra k R] {f : R⸨X⸩} {lam : Y} {c d : ℤ}
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (representationBound k H V c d).obj (op (op (.of k R[ε])))) :
    f ∈ lattice k R (d + P.toLinearMap (P.root i + x) lam) := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hx
  have hξv := D.differential_ne_zero_of_mem_adjointWeightSpace hV hv hv₀ hxi hξ hξ₀
  rw [T.cocharacter_def] at h
  have hf := HopfAlgebra.mem_lattice_of_loopGrassmannianDeformation_mem_representationBound
    (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) hξ hv hξv h
  have hp := P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i + x)) lam
  rw [toAdd_ofAdd] at hp
  rwa [← hp, ofAdd_add]

end Upper

end SplitMaximalTorus.RootGroups

end TauCeti
