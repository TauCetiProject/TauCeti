/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CorootTangent
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.FinkelbergMirkovic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.Basic
public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.TestWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Weight
import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.CartanBound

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
least such gap is `RootPairing.Base.ModPAbelianLabelling.cartanTangentBound`.

The Finkelberg–Mirković bound involves the representations `∇(ν)` of all dominant weights `ν`. Let
`M` be the character lattice of a reduced root datum `P` with base `b`, let `G` be smooth and
connected, let `D(M) → G` be a closed immersion whose nontrivial adjoint weights are roots of `P`,
and let the cocharacter `ψ` of `D(M)` which defines the bound be positive on the simple roots.
Suppose that `D(M)` contains the centralizer of `ψ` in `G`, and that the simple reflections are
induced by elements of the Weyl group of `D(M)` in `G`. Then the representations `∇(ν)` are not
zero, and all weights in the Weyl orbit of `ν` occur in them. Under the same hypotheses let `μ` be a
mod-`p` abelian coweight, let `lam ≤ μ` be a dominant coweight, and let a family of minuscule test
weights be given. In every block of type `D^ℍ` let `2 ≠ 0` in `k` and let `lam` vanish at one of the
two simple roots at the fork. Let `d` be a tangent vector of `D(M)` such that the deformation
`(1 + ε d) t^lam` satisfies the Finkelberg–Mirković bound of `μ`. The conditions for the test
weights and for the characters orthogonal to all coroots show that every polar coefficient of `d`
lies in the span of the simple coroots, and the coefficient of `t⁻ⁿ` involves only the coroots
`αᵢ^∨` for which `lam + n αᵢ^∨` lies in the saturated set of `μ`.

There is no statement here in the other direction, on the existence of tangent vectors to the affine
Schubert variety. The equality is proved in
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.CartanTangent`.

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
* `algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound`: the bound
  given by the weights in the Weyl orbit of a dominant weight, under the hypotheses on `G`, `D(M)`
  and `ψ` given above.
* `exists_mapValueLinear_coeff_eq_corootTangent_of_mem_finkelbergMirkovicBound`: the polar
  coefficients of the tangent vectors lie in the span of the simple coroots with long strings, under
  the same hypotheses on `G`, `D(M)` and `ψ` and the conditions on `μ`, `lam`, the test weights and
  the blocks of type `D^ℍ` given above.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Theorem 4.3.2 and Proposition 4.3.4.
-/

public section

open CategoryTheory Opposite RootPairing TauCeti.Cocharacter TauCeti.DiagonalizableGroup
  TauCeti.FunctorOfPoints TauCeti.LaurentSeries
open scoped DualNumber LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v w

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
  have hw (y : X) := (e.exteriorPower n).diagonalizableGroupWeightSpace_ne_bot_iff π.toCoalgHom
    (e.exteriorPower_mem_diagonalizableGroupWeightSpace π he) (x := y)
  rw [← d.algEquivSelf_apply_single_prod, ← pairing_prod_left]
  refine algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_positiveLoopOrbitClosure
    (V := ⋀[k]^n V) (fun y hy ↦ ?_) h ((hw _).mpr ⟨⟨s, hs⟩, rfl⟩)
  obtain ⟨t, rfl⟩ := (hw y).mp hy
  exact pairing_prod_left _ x ψ' ▸ hm _ t.property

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
  rw [RootPairing.Base.algEquivSelf_corootTangent_smul_single, toAdd_ofAdd,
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

section Orbit

/-! The next two theorems use the standing hypotheses of
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.FinkelbergMirkovic`: the
group `G` is smooth and connected, `D(M) → G` is a closed immersion (`hπ`), the nontrivial adjoint
weights are roots (`hroot`), `ψ` is positive on the simple roots (`hψ`), and the simple reflections
are induced by elements of the Weyl group of `D(M)` in `G` (`hW`). Moreover `D(M)` contains the
centralizer of `ψ` (`hlevi`), so that every dominant weight `ν` extends to the opposite Borel
subgroup and `∇(ν) ≠ 0`. -/

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {hπ : Function.Surjective π}
  (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
  (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)
  (hlevi : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
  (hW : ∀ i ∈ b.support, ∃ σ ∈ BialgHom.weylGroup π hπ,
    ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))
  {d : Derivation k (MonoidAlgebra k (Multiplicative M))
    (Bialgebra.CounitAlgebra k (MonoidAlgebra k (Multiplicative M)) R⸨X⸩)}
  (h : loopGrassmannianDeformation
    (loopGrassmannianClass (loopPoint R (π.cocharacter (P.coweightCocharacter lam))))
      (derivationComp π d) ∈ (finkelbergMirkovicBound b π ψ μ).obj (op (op (.of k R[ε]))))

include hroot hψ hlevi hW h

/-- **The Weyl orbits of dominant weights bound the diagonalizable part of the Finkelberg–Mirković
bound.** Under the standing hypotheses of this section, let the deformation `(1 + ε d) t^lam` of the
class of `t^lam` satisfy the Finkelberg–Mirković bound of `μ`. Then
`d(y) ∈ t^(⟨y, lam⟩ - ⟨ν, μ⟩) R⟦t⟧` for every dominant weight `ν` and every weight `y` in its Weyl
orbit. -/
theorem algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound
    {ν y : M} (hν : ν ∈ dominantChamber P b) (hy : y ∈ MulAction.orbit P.weylGroup ν) :
    Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k (Multiplicative M)) R⸨X⸩
      (d (MonoidAlgebra.single (.ofAdd y) 1)) ∈
        lattice k R (P.toLinearMap y lam - P.toLinearMap ν μ) := by
  obtain ⟨χ, hχ, -⟩ := BialgHom.existsUnique_groupLike_liftBialgHom_eq_single (ψ := ψ⁻¹) hπ
    (by rwa [BialgHom.cocharacter_inv, leviDefiningHopfIdeal_oppositeCocharacter]) (.ofAdd ν)
  exact ((loopGrassmannianDeformation_loopPoint_derivationComp_mem_finkelbergMirkovicBound_iff.mp
    h).2 ν hν χ hχ y (BialgHom.weightSpace_oppositeParabolicInduced_ne_bot_of_mem_orbit hπ hW hχ
      ((BialgHom.oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber hroot hψ hπ hlevi hW
        hχ).mpr hν) hy)).2

/-- **The polar coefficients of Cartan tangent vectors lie in the span of the coroots with long
strings.** Under the standing hypotheses of this section, let `μ` be a mod-`p` abelian coweight for
the labelling `L`, let `ω` be a family of minuscule test weights, and let `lam ≤ μ` be dominant. In
every block of type `D^ℍ` let `2 ≠ 0` in `k` and let `lam` vanish at one of the two simple roots at
the fork. If the deformation `(1 + ε d) t^lam` of the class of `t^lam` satisfies the
Finkelberg–Mirković bound of `μ`, then for every `m < 0` the coefficient of `tᵐ` in `d` has the form
`∑ᵢ cᵢ ⊗ αᵢ^∨` with `-m ≤ k_(-αᵢ)` whenever `cᵢ ≠ 0`. Here `k_(-αᵢ)` is the largest `n` for which
`lam + n αᵢ^∨` lies in the saturated set of `μ`. -/
theorem exists_mapValueLinear_coeff_eq_corootTangent_of_mem_finkelbergMirkovicBound
    {κ : Type*} {L : b.ModPAbelianLabelling κ} {ω : b.support → M} (hω : L.IsMinusculeTestFamily ω)
    (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hle : P.flip.rootLE b.flip lam μ)
    (hD : ∀ j n, L.type j = .DH n → (2 : k) ≠ 0 ∧
      ∃ i : Fin (L.type j).dynkinType.rank, (i : ℕ) < 2 ∧ P.root' (L.node.symm ⟨j, i⟩) lam = 0)
    {m : ℤ} (hm : m < 0) :
    ∃ c : b.support → R, Derivation.mapValueLinear (HahnSeries.coeff.linearMap m) d =
        b.corootTangent k c ∧
      ∀ i, c i ≠ 0 → -m ≤ P.flip.saturatedStringLength b.flip μ lam (P.reflectionPerm i i) := by
  have hcoeff {ν y : M} (hν : ν ∈ dominantChamber P b) (hy : y ∈ MulAction.orbit P.weylGroup ν)
      (hgap : P.toLinearMap ν μ - P.toLinearMap y lam < -m) :
      tangentLinearEquiv k M R (Derivation.mapValueLinear (HahnSeries.coeff.linearMap m) d) y =
        0 := by
    rw [tangentLinearEquiv_apply, Derivation.algEquivSelf_mapValueLinear_coeff_apply]
    exact mem_lattice_iff.mp
      (algEquivSelf_mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound
        hroot hψ hlevi hW h hν hy) m (by omega)
  have h₀ (χ : M) (hχ : ∀ i ∈ b.support, P.coroot' i χ = 0) :
      tangentLinearEquiv k M R (Derivation.mapValueLinear (HahnSeries.coeff.linearMap m) d) χ =
        0 := by
    -- A character orthogonal to the coroots is dominant, and pairs equally with `lam` and `μ`.
    refine hcoeff ((mem_dominantChamber P b χ).mpr fun i hi ↦ (hχ i hi).ge)
      (MulAction.mem_orbit_self χ) ?_
    have := P.flip.map_le_map_of_rootLE b.flip (-(P.toLinearMap χ).toAddMonoidHom)
      (fun i hi ↦ by simpa using (hχ i hi).le) hle
    simp only [neg_apply, LinearMap.toAddMonoidHom_coe, neg_le_neg_iff] at this
    omega
  have h₂ (h2 : (2 : k) ≠ 0) (x : R) (hx : 2 • x = 0) : x = 0 :=
    (smul_eq_zero_iff_right h2).mp (by rwa [ofNat_smul_eq_nsmul])
  obtain ⟨c, hc, hck⟩ := hω.exists_cartanDifferential_eq_and_le_saturatedStringLength
    hμ hlam hle (fun j n hj ↦ (hD j n hj).imp_left h₂) h₀ (n := -m) <|
      Base.ModPAbelianLabelling.forall_mem_testGaps.mpr fun i hi χ hχ hne ↦
        not_lt.mp fun hlt ↦ hne (hcoeff (hω.mem_dominantChamber hi) hχ hlt)
  refine ⟨c, (tangentLinearEquiv k M R).injective (hc.symm.trans (LinearMap.ext fun χ ↦ ?_)), hck⟩
  rw [tangentLinearEquiv_apply, Base.algEquivSelf_corootTangent_single, toAdd_ofAdd]

end Orbit

end FinkelbergMirkovic

end TauCeti.HopfAlgebra
