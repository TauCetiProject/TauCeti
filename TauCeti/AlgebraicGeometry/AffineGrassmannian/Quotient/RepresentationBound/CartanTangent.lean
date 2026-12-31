/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CorootTangent
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.FinkelbergMirkovic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike

/-!
# Cartan tangent vectors in a representation bound

Let `G = Spec H` be an affine group over a field `k`, and let `D(X) → G` be a homomorphism from a
diagonalizable group, for instance the inclusion of a split maximal torus. A tangent vector `d` of
`D(X)` with values in `R⸨t⸩` and a cocharacter `ψ` define the loop `(1 + ε d) t^ψ` over `R[ε]`, and
hence a deformation of the point `t^ψ` of the loop Grassmannian. Since `D(X)` is commutative, the
value of this loop at a character `x` is `t^⟨x, ψ⟩ (1 + ε d(x))`, where `d(x)` is the differential
of `x` at `d`. So the bounds given by a representation `V` become conditions on the orders of the
Laurent series `d(x)` for the weights `x` of `V`. These conditions are necessary and sufficient, and
hold in every characteristic.

The affine Schubert variety of a cocharacter `ψ'` satisfies the bounds given by the weights of `V`
at `ψ'`. This gives an upper bound on its tangent vectors at `t^ψ` in the direction of `D(X)`: if
`⟨y, ψ'⟩ ≤ m` for all weights `y` of `V`, then `d(x) ∈ t^(⟨x, ψ⟩ - m) R⟦t⟧` for all weights `x` of
`V`. The exterior powers of a representation give further bounds, and characters of `G` have no
poles on these tangent vectors.

For `d = f η` with `η = ∑ᵢ cᵢ ⊗ αᵢ^∨` in the span of the simple coroots, the differential of a
weight `χ` is `dχ(η) f`. If `dχ(η) ≠ 0`, this bounds the pole order of `f` by the gap
`m - ⟨χ, lam⟩`. For `m = ⟨ωᵢ, μ⟩` and `χ` in the Weyl orbit of a minuscule test weight `ωᵢ`, the
least such gap is `RootPairing.Base.ModPAbelianLabelling.cartanTangentBound`. That there are
representations of `G` with highest weight `ωᵢ` is not proved here, and the bound by this least gap
is not stated. There is no statement in the other direction, on the existence of tangent vectors to
the affine Schubert variety.

## Main results

In the namespace `TauCeti.HopfAlgebra`:

* `loopGrassmannianDeformation_loopPoint_derivationComp_mem_representationBound_iff` and
  `derivationComp_mem_loopGrassmannianTangentVectors_representationBound_iff`: the tangent vectors
  of a diagonalizable subgroup in a representation bound.
* `algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure`: the upper
  bound on such tangent vectors of an affine Schubert variety.
* `sum_algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure`: the
  upper bounds given by exterior powers.
* `algEquivSelf_mem_lattice_zero_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure`:
  characters of `G` have no poles on these tangent vectors.
* `mem_lattice_of_loopGrassmannianDeformation_corootTangent_mem_positiveLoopOrbitClosure`: the bound
  on the multiples of an element in the span of the simple coroots.
* `loopGrassmannianDeformation_loopPoint_derivationComp_mem_finkelbergMirkovicBound_iff` and
  `mem_lattice_of_loopGrassmannianDeformation_corootTangent_mem_finkelbergMirkovicBound`: the same
  for the Finkelberg–Mirković bound.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Theorem 4.3.2 and Proposition 4.3.4.
-/

public section

open CategoryTheory Opposite RootPairing WithConv TrivSqZeroExt TauCeti.Cocharacter
  TauCeti.DiagonalizableGroup TauCeti.FunctorOfPoints TauCeti.LaurentSeries
open scoped DualNumber LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v w

/-! ### Deformations along a diagonalizable subgroup -/

section Deformation

variable {k : Type u} [CommRing k] {X : Type*} [CommGroup X] {ψ : X →* Multiplicative ℤ}

/-- **The values of the loop `(1 + ε d) t^ψ`** of a diagonalizable group `D(X)`, for a tangent
vector `d` of `D(X)` with values in `R⸨t⸩`. The value at a character `x` lies in `tᵃ R[ε]⟦t⟧`
exactly when `t^⟨x, ψ⟩` lies in `tᵃ R⟦t⟧` and the differential `d(x)` of `x` lies in
`t^(a - ⟨x, ψ⟩) R⟦t⟧`. If `R ≠ 0`, the first condition is `a ≤ ⟨x, ψ⟩`. -/
theorem derivationMulEquivLoopTangentKer_mul_loopPoint_apply_single_mem_lattice_iff {R : Type*}
    [CommRing R] [Algebra k R]
    {d : Derivation k (MonoidAlgebra k X) (Bialgebra.CounitAlgebra k (MonoidAlgebra k X) R⸨X⸩)}
    {a : ℤ} {x : X} :
    ((derivationMulEquivLoopTangentKer k (MonoidAlgebra k X) R (.ofAdd d)).val *
      loopPoint R[ε] ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ)).ofConv
        (MonoidAlgebra.single x 1) ∈ lattice k R[ε] a ↔
      HahnSeries.single (pairing x ψ) (1 : R) ∈ lattice k R a ∧
        Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) R⸨X⸩
          (d (MonoidAlgebra.single x 1)) ∈ lattice k R (a - pairing x ψ) := by
  have h1 (n : ℤ) : (algebraMap k R⸨X⸩ (Coalgebra.counit (MonoidAlgebra.single x (1 : k)))).coeff
      (n - pairing x ψ) = (HahnSeries.single (pairing x ψ) (1 : R)).coeff n := by
    rw [MonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one,
      ← HahnSeries.single_zero_one]
    simp [HahnSeries.coeff_single, sub_eq_zero]
  have hv : ((derivationMulEquivLoopTangentKer k (MonoidAlgebra k X) R (.ofAdd d)).val *
      loopPoint R[ε] ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ)).ofConv
        (MonoidAlgebra.single x 1) = HahnSeries.single (pairing x ψ) 1 *
          (derivationMulEquivLoopTangentKer k (MonoidAlgebra k X) R (.ofAdd d)).val.ofConv
            (MonoidAlgebra.single x 1) := by
    simp [AlgHom.convMul_apply, loopPoint_apply_single, mul_comm]
  simp only [hv, mem_lattice_iff, HahnSeries.coeff_single_mul, one_mul, TrivSqZeroExt.ext_iff,
    coeff_derivationMulEquivLoopTangentKer_apply_ofConv, toAdd_ofAdd, fst_add, snd_add, fst_inl,
    fst_inr, snd_inl, snd_inr, add_zero, zero_add, fst_zero, snd_zero, h1, forall₂_and]
  refine and_congr_right fun _ ↦ ⟨fun h n hn ↦ ?_, fun h n hn ↦ h _ (by omega)⟩
  simpa using h (n + pairing x ψ) (by omega)

/-- **The deformation of `t^ψ` along a diagonalizable subgroup.** Let `π` present a homomorphism
`D(X) → G`. The deformation of the class of `t^ψ` by the image of a tangent vector `d` of `D(X)` is
the class of the image of the loop `(1 + ε d) t^ψ` of `D(X)`. -/
theorem loopGrassmannianDeformation_loopPoint_derivationComp {H : Type v} [CommRing H]
    [_root_.HopfAlgebra k H] (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ)
    {R : Type u} [CommRing R] [Algebra k R]
    (d : Derivation k (MonoidAlgebra k X) (Bialgebra.CounitAlgebra k (MonoidAlgebra k X) R⸨X⸩)) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (derivationComp π d) = loopGrassmannianClass (BialgHom.mapDomain π
        ((derivationMulEquivLoopTangentKer k (MonoidAlgebra k X) R (.ofAdd d)).val *
          loopPoint R[ε] ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ))) := by
  rw [loopGrassmannianDeformation_loopGrassmannianClass, mapValue_loopPoint, map_mul,
    mapDomain_derivationMulEquivLoopTangentKer, BialgHom.mapDomain_loopPoint_cocharacter_id,
    toAdd_ofAdd]

end Deformation

/-! ### Bounds on the tangent vectors of a diagonalizable subgroup -/

section Bound

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {V : Type w} [AddCommGroup V] [Module k V] [Comodule k H V]
  {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ ψ' : X →* Multiplicative ℤ}
  {R : Type u} [CommRing R] [Algebra k R]
  {d : Derivation k (MonoidAlgebra k X) (Bialgebra.CounitAlgebra k (MonoidAlgebra k X) R⸨X⸩)}

/-- **The tangent vectors of a diagonalizable subgroup in a representation bound.** Let `V` be a
representation of `G` over a field, and `d` a tangent vector of `D(X)` with values in `R⸨t⸩`. The
deformation `(1 + ε d) t^ψ` of the class of `t^ψ` satisfies the bounds `a` and `b` given by `V`
exactly when this class does and, for all weights `x` of `V`, the differential `d(x)` lies in
`t^(a - ⟨x, ψ⟩) R⟦t⟧` and in `t^(b + ⟨x, ψ⟩) R⟦t⟧`. -/
theorem loopGrassmannianDeformation_loopPoint_derivationComp_mem_representationBound_iff {a b : ℤ} :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
        (derivationComp π d) ∈ (representationBound k H V a b).obj (op (op (.of k R[ε]))) ↔
      loopGrassmannianClass (loopPoint R (π.cocharacter ψ)) ∈
          (representationBound k H V a b).obj (op (op (.of k R))) ∧
        ∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ →
          Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) R⸨X⸩
              (d (MonoidAlgebra.single x 1)) ∈ lattice k R (a - pairing x ψ) ∧
            Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) R⸨X⸩
              (d (MonoidAlgebra.single x 1)) ∈ lattice k R (b + pairing x ψ) := by
  rw [loopGrassmannianDeformation_loopPoint_derivationComp,
    loopGrassmannianClass_mapDomain_mem_representationBound_iff,
    ← BialgHom.mapDomain_loopPoint_cocharacter_id (R := R) (π := π),
    loopGrassmannianClass_mapDomain_mem_representationBound_iff, ← forall₂_and]
  simp only [derivationMulEquivLoopTangentKer_mul_loopPoint_apply_single_mem_lattice_iff,
    Derivation.algEquivSelf_apply_single_inv, loopPoint_apply_single, neg_mem_iff, pairing_inv_left,
    sub_neg_eq_add, and_and_and_comm]

/-- **The diagonalizable part of the tangent space of a representation bound.** Let the class of
`t^ψ` satisfy the bounds `a` and `b` given by a representation `V` over a field. A tangent vector
`d` of `D(X)` with values in `k⸨t⸩` is tangent to the subfunctor of these bounds at `t^ψ` exactly
when, for all weights `x` of `V`, the differential `d(x)` lies in `t^(a - ⟨x, ψ⟩) k⟦t⟧` and in
`t^(b + ⟨x, ψ⟩) k⟦t⟧`. -/
theorem derivationComp_mem_loopGrassmannianTangentVectors_representationBound_iff {a b : ℤ}
    (hz : loopGrassmannianClass (loopPoint k (π.cocharacter ψ)) ∈
      (representationBound k H V a b).obj (op (op (.of k k))))
    {d : Derivation k (MonoidAlgebra k X) (Bialgebra.CounitAlgebra k (MonoidAlgebra k X) k⸨X⸩)} :
    derivationComp π d ∈
        loopGrassmannianTangentVectors (isClosedSubfunctor_representationBound k H V a b) hz ↔
      ∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ →
        Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) k⸨X⸩
            (d (MonoidAlgebra.single x 1)) ∈ lattice k k (a - pairing x ψ) ∧
          Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) k⸨X⸩
            (d (MonoidAlgebra.single x 1)) ∈ lattice k k (b + pairing x ψ) := by
  rw [mem_loopGrassmannianTangentVectors_iff,
    loopGrassmannianDeformation_loopPoint_derivationComp_mem_representationBound_iff,
    and_iff_right hz]

/-- **An upper bound on the tangent vectors of a diagonalizable subgroup.** Let `V` be a
representation of `G` over a field with `⟨y, ψ'⟩ ≤ m` for all weights `y` of `V`. If the deformation
`(1 + ε d) t^ψ` of the class of `t^ψ` lies in the affine Schubert variety of `ψ'`, the closure of
the orbit of `t^ψ'`, then `d(x) ∈ t^(⟨x, ψ⟩ - m) R⟦t⟧` for all weights `x` of `V`. -/
theorem algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure {m : ℤ}
    (hm : ∀ y, weightSpace V π.toCoalgHom y ≠ ⊥ → pairing y ψ' ≤ m)
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (derivationComp π d) ∈ (positiveLoopOrbitClosure (loopPoint k (π.cocharacter ψ'))).obj
        (op (op (.of k R[ε])))) {x : X} (hx : weightSpace V π.toCoalgHom x ≠ ⊥) :
    Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) R⸨X⸩
      (d (MonoidAlgebra.single x 1)) ∈ lattice k R (pairing x ψ - m) := by
  -- Replace `V` by a finite-dimensional subrepresentation `N` which has the weight `x`. Its weights
  -- are also bounded below, so the affine Schubert variety satisfies a bound given by `N`.
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hx
  obtain ⟨N, hN, hvN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) v
  have : Module.Finite k N := hN
  have hw (y : X) := weightSpace_subcomodule N π.toCoalgHom y
  obtain ⟨a, ha⟩ := ((finite_setOf_weightSpace_ne_bot N π.toCoalgHom).image
    (pairing · ψ')).bddBelow
  have hle : positiveLoopOrbitClosure (loopPoint k (π.cocharacter ψ')) ≤
      representationBound k H N a (-m) := by
    rw [positiveLoopOrbitClosure_le_iff (isClosedSubfunctor_representationBound k H N a (-m)),
      positiveLoopOrbit_loopPoint_le_representationBound_iff]
    refine fun y hy ↦ ⟨ha (Set.mem_image_of_mem _ hy), (hm y fun hy' ↦ hy ?_).trans_eq
      (neg_neg m).symm⟩
    rw [hw, hy', Submodule.comap_bot]
    exact LinearMap.ker_eq_bot_of_injective Subtype.val_injective
  have hxN : weightSpace N π.toCoalgHom x ≠ ⊥ := by
    rw [hw]
    exact (Submodule.ne_bot_iff _).mpr ⟨⟨v, hvN⟩, hv, fun h ↦ hv₀ (congrArg Subtype.val h)⟩
  rw [sub_eq_neg_add]
  exact ((loopGrassmannianDeformation_loopPoint_derivationComp_mem_representationBound_iff.mp
    (hle _ h)).2 x hxN).2

attribute [local instance] Comodule.exteriorPower in
/-- **The upper bounds given by exterior powers.** Let `V` be a representation of `G` over a field
with a basis of vectors of weights `x i`, and suppose that `∑ i ∈ s, ⟨x i, ψ'⟩ ≤ m` for all sets
`s` of `n` indices. If the deformation `(1 + ε d) t^ψ` of the class of `t^ψ` lies in the affine
Schubert variety of `ψ'`, then
`∑ i ∈ s, d(x i) ∈ t^(∑ i ∈ s, ⟨x i, ψ⟩ - m) R⟦t⟧` for all sets `s` of `n` indices. -/
theorem sum_algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure
    {ι : Type*} (e : Module.Basis ι k V) {x : ι → X}
    (he : ∀ i, e i ∈ weightSpace V π.toCoalgHom (x i)) {n : ℕ} {m : ℤ}
    (hm : ∀ s : Finset ι, s.card = n → ∑ i ∈ s, pairing (x i) ψ' ≤ m)
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (derivationComp π d) ∈ (positiveLoopOrbitClosure (loopPoint k (π.cocharacter ψ'))).obj
        (op (op (.of k R[ε])))) {s : Finset ι} (hs : s.card = n) :
    ∑ i ∈ s, Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) R⸨X⸩
      (d (MonoidAlgebra.single (x i) 1)) ∈ lattice k R (∑ i ∈ s, pairing (x i) ψ - m) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hprod (s : Finset ι) (ψ : X →* Multiplicative ℤ) :
      pairing (∏ i ∈ s, x i) ψ = ∑ i ∈ s, pairing (x i) ψ := by
    simp [pairing_def, toAdd_prod]
  have hw (y : X) := (e.exteriorPower n).diagonalizableGroupWeightSpace_ne_bot_iff π.toCoalgHom
    (e.exteriorPower_mem_diagonalizableGroupWeightSpace π he) (x := y)
  rw [← d.algEquivSelf_apply_single_prod, ← hprod]
  refine algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure
    (V := ⋀[k]^n V) (fun y hy ↦ ?_) h ((hw _).mpr ⟨⟨s, hs⟩, rfl⟩)
  obtain ⟨t, rfl⟩ := (hw y).mp hy
  exact hprod _ ψ' ▸ hm _ t.property

/-- **Characters of `G` are regular on the tangent vectors of an affine Schubert variety.** Let the
character `c` of `G` restrict to the character `x` of `D(X)`. If the deformation `(1 + ε d) t^ψ` of
the class of `t^ψ` lies in the affine Schubert variety of `ψ'`, then `d(x) ∈ R⟦t⟧`. -/
theorem algEquivSelf_mem_lattice_zero_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure
    (c : GroupLike k H) {x : X} (hc : π c.val = MonoidAlgebra.single x 1)
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (derivationComp π d) ∈ (positiveLoopOrbitClosure (loopPoint k (π.cocharacter ψ'))).obj
        (op (op (.of k R[ε])))) :
    Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k X) R⸨X⸩
      (d (MonoidAlgebra.single x 1)) ∈ lattice k R 0 := by
  classical
  -- The one-dimensional representation of `c` has the weight `x` only.
  let : Comodule k H k := Comodule.groupLike c
  have hw := weightSpace_groupLike k π.toCoalgHom c hc
  have hle : positiveLoopOrbitClosure (loopPoint k (π.cocharacter ψ')) ≤
      representationBound k H k (pairing x ψ') (-pairing x ψ') := by
    rw [positiveLoopOrbitClosure_le_iff (isClosedSubfunctor_representationBound k H _ _ _),
      positiveLoopOrbit_loopPoint_le_representationBound_iff]
    intro y hy
    obtain rfl : y = x := by_contra fun hne ↦ hy (by rw [hw, ite_eq_right hne])
    simp
  have := (loopGrassmannianDeformation_loopPoint_derivationComp_mem_representationBound_iff.mp
    (hle _ h)).2 x (by rw [hw, ite_eq_left rfl]; exact top_ne_bot)
  -- One of the exponents `⟨x, ψ'⟩ - ⟨x, ψ⟩` and `⟨x, ψ⟩ - ⟨x, ψ'⟩` is nonnegative.
  obtain hψ | hψ := le_total (pairing x ψ) (pairing x ψ')
  · exact lattice_antitone (by omega) this.1
  · exact lattice_antitone (by omega) this.2

end Bound

/-! ### The span of the simple coroots -/

section Coroot

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {b : P.Base}
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)} {μ lam : N}
  {R : Type u} [CommRing R] [Algebra k R]

/-- Let `η = ∑ᵢ cᵢ ⊗ αᵢ^∨`, with `cᵢ` in the field `k`, and let `dχ(η) ≠ 0`. The differential of `χ`
at `f η` is `dχ(η) f`, so it lies in `tᵃ R⟦t⟧` exactly when `f` does. -/
theorem algEquivSelf_corootTangent_mem_lattice_iff {c : b.support → k} {χ : M}
    (hχ : b.cartanDifferential c χ ≠ 0) {f : R⸨X⸩} {a : ℤ} :
    Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k (Multiplicative M)) R⸨X⸩
      (b.corootTangent k (fun i ↦ c i • f) (MonoidAlgebra.single (.ofAdd χ) 1)) ∈ lattice k R a ↔
        f ∈ lattice k R a := by
  have h : b.cartanDifferential (fun i ↦ c i • f) χ = b.cartanDifferential c χ • f := by
    simp only [RootPairing.Base.cartanDifferential_apply, Finset.sum_smul, smul_assoc]
  rw [RootPairing.Base.algEquivSelf_corootTangent_single, toAdd_ofAdd, h,
    Submodule.smul_mem_iff _ hχ]

/-- **The Cartan bound given by one weight.** Let `V` be a representation of `G` over a field with
`⟨y, μ⟩ ≤ m` for all weights `y` of `V`, and let `η = ∑ᵢ cᵢ ⊗ αᵢ^∨`, with `cᵢ` in `k`. If the
deformation `(1 + ε f η) t^lam` of the class of `t^lam` lies in the affine Schubert variety of `μ`,
then `f ∈ t^(⟨χ, lam⟩ - m) R⟦t⟧` for every weight `χ` of `V` with `dχ(η) ≠ 0`. The coweights `lam`
and `μ` are arbitrary. -/
theorem mem_lattice_of_loopGrassmannianDeformation_corootTangent_mem_positiveLoopOrbitClosure
    {V : Type w} [AddCommGroup V] [Module k V] [Comodule k H V] {m : ℤ}
    (hm : ∀ y : M, weightSpace V π.toCoalgHom (.ofAdd y) ≠ ⊥ → P.toLinearMap y μ ≤ m)
    {c : b.support → k} {f : R⸨X⸩}
    (h : loopGrassmannianDeformation
      (loopGrassmannianClass (loopPoint R (π.cocharacter (P.coweightCocharacter lam))))
        (derivationComp π (b.corootTangent k fun i ↦ c i • f)) ∈
          (positiveLoopOrbitClosure (loopPoint k (π.cocharacter (P.coweightCocharacter μ)))).obj
            (op (op (.of k R[ε]))))
    {χ : M} (hχ : weightSpace V π.toCoalgHom (.ofAdd χ) ≠ ⊥)
    (hχc : b.cartanDifferential c χ ≠ 0) :
    f ∈ lattice k R (P.toLinearMap χ lam - m) := by
  rw [← algEquivSelf_corootTangent_mem_lattice_iff hχc, ← P.pairing_ofAdd_coweightCocharacter]
  refine algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure
    (fun y hy ↦ ?_) h hχ
  simpa [pairing_def] using hm y.toAdd hy

end Coroot

/-! ### The Finkelberg–Mirković bound -/

section FinkelbergMirkovic

variable {k H M : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [AddCommGroup M]
  {ι N : Type*} [Finite ι] [AddCommGroup N] {P : RootPairing ι ℤ M N} [P.IsReduced] {b : P.Base}
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)} {ψ : Multiplicative M →* Multiplicative ℤ}
  {μ lam : N} {R : Type u} [CommRing R] [Algebra k R]

/-- **The tangent vectors of a diagonalizable subgroup in the Finkelberg–Mirković bound.** Let `d`
be a tangent vector of `D(M)` with values in `R⸨t⸩`. The deformation `(1 + ε d) t^lam` of the class
of `t^lam` satisfies the Finkelberg–Mirković bound of `μ` exactly when this class does and, for all
dominant weights `ν` and all weights `y` of a representation `∇(ν)` induced from a character of the
opposite Borel subgroup extending `ν`, the differential `d(y)` lies in
`t^(⟨w₀ ν, μ⟩ - ⟨y, lam⟩) R⟦t⟧` and in `t^(⟨y, lam⟩ - ⟨ν, μ⟩) R⟦t⟧`. -/
theorem loopGrassmannianDeformation_loopPoint_derivationComp_mem_finkelbergMirkovicBound_iff
    {d : Derivation k (MonoidAlgebra k (Multiplicative M))
      (Bialgebra.CounitAlgebra k (MonoidAlgebra k (Multiplicative M)) R⸨X⸩)} :
    loopGrassmannianDeformation
        (loopGrassmannianClass (loopPoint R (π.cocharacter (P.coweightCocharacter lam))))
          (derivationComp π d) ∈ (finkelbergMirkovicBound b π ψ μ).obj (op (op (.of k R[ε]))) ↔
      loopGrassmannianClass (loopPoint R (π.cocharacter (P.coweightCocharacter lam))) ∈
          (finkelbergMirkovicBound b π ψ μ).obj (op (op (.of k R))) ∧
        ∀ ν ∈ dominantChamber P b,
          ∀ χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal),
            Bialgebra.Quotient.liftBialgHom _ π
              (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
                MonoidAlgebra.single (.ofAdd ν) 1 →
            ∀ y : M, weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom (.ofAdd y) ≠ ⊥ →
              Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k (Multiplicative M)) R⸨X⸩
                  (d (MonoidAlgebra.single (.ofAdd y) 1)) ∈
                lattice k R (P.toLinearMap (longestElement P b • ν) μ - P.toLinearMap y lam) ∧
              Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k (Multiplicative M)) R⸨X⸩
                  (d (MonoidAlgebra.single (.ofAdd y) 1)) ∈
                lattice k R (P.toLinearMap y lam - P.toLinearMap ν μ) := by
  simp only [mem_finkelbergMirkovicBound_iff,
    loopGrassmannianDeformation_loopPoint_derivationComp_mem_representationBound_iff,
    Multiplicative.forall, RootPairing.pairing_ofAdd_coweightCocharacter, neg_add_eq_sub,
    ← forall₂_and]

/-- **The Cartan bound given by the Finkelberg–Mirković bound.** Let `η = ∑ᵢ cᵢ ⊗ αᵢ^∨`, with `cᵢ`
in `k`. If the deformation `(1 + ε f η) t^lam` of the class of `t^lam` satisfies the
Finkelberg–Mirković bound of `μ`, then `f ∈ t^(⟨y, lam⟩ - ⟨ν, μ⟩) R⟦t⟧` for every dominant weight
`ν` and every weight `y` with `dy(η) ≠ 0` of a representation `∇(ν)` induced from a character of
the opposite Borel subgroup extending `ν`. -/
theorem mem_lattice_of_loopGrassmannianDeformation_corootTangent_mem_finkelbergMirkovicBound
    {c : b.support → k} {f : R⸨X⸩}
    (h : loopGrassmannianDeformation
      (loopGrassmannianClass (loopPoint R (π.cocharacter (P.coweightCocharacter lam))))
        (derivationComp π (b.corootTangent k fun i ↦ c i • f)) ∈
          (finkelbergMirkovicBound b π ψ μ).obj (op (op (.of k R[ε]))))
    {ν : M} (hν : ν ∈ dominantChamber P b)
    {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}
    (hχ : Bialgebra.Quotient.liftBialgHom _ π
      (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
        MonoidAlgebra.single (.ofAdd ν) 1)
    {y : M} (hy : weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom (.ofAdd y) ≠ ⊥)
    (hyc : b.cartanDifferential c y ≠ 0) :
    f ∈ lattice k R (P.toLinearMap y lam - P.toLinearMap ν μ) :=
  (algEquivSelf_corootTangent_mem_lattice_iff hyc).mp
    ((loopGrassmannianDeformation_loopPoint_derivationComp_mem_finkelbergMirkovicBound_iff.mp h).2
      ν hν χ hχ y hy).2

end FinkelbergMirkovic

end TauCeti.HopfAlgebra
