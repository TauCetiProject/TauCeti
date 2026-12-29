/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected.DualSelmer
public import TauCeti.NumberTheory.GaloisRepresentation.TaylorWilesDatum.Existence
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
import TauCeti.NumberTheory.GaloisRepresentation.Protected.Restriction
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Finiteness
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Taylor–Wiles primes with a protected place

Let `F` be a number field, `p ≥ 5` a prime and `ρbar : G_F →* GL₂(k)` a residual representation
with open kernel whose image is conjugate to `SL(2, 𝔽_p)`. Let `M` be a discrete `G_F`-module
identified with `ad⁰ ρbar`. In the Taylor–Wiles method with a protected place, `M` is the Tate twist
`ad⁰ ρbar(1)`, identified with `ad⁰ ρbar` through the trace form when `μ_p ⊂ F`
(`TauCeti.adZeroKummerDual`).

Let `T` be a set of finite places of `F` (in applications the framed places, those above `p` among
them), at which the dual Selmer group imposes no condition. For a set `Q` of finite places, this
file works with the group

```text
H_Q = {classes of H¹(G_F, M) unramified outside T ∪ Q and locally trivial at Q},
```

that is, `TauCeti.GaloisRep.unramifiedOutsideH1 F k M (T ∪ Q) ⊓
TauCeti.GaloisRep.locallyTrivialH1 F k M Q`, defined by the inertia and decomposition groups of
primes of `F^alg`. In particular `H_∅` is the group of the classes unramified outside `T`.

When `μ_p ⊂ F`, this is the dual Selmer group that imposes no condition at `T` and the dual
condition `L_v^⊥` of the unipotent-inertia condition at a set `P`, disjoint from `T`, of protected
places prime to `p` (`TauCeti.GaloisRep.unipotentInertiaDualSelmerH1`,
`TauCeti.GaloisRep.unipotentInertiaDualSelmerH1_eq_inf`): at a protected place, `L_v^⊥` is vanishing
on inertia.

If `H_∅` is finite-dimensional and some prime above a place outside `T` has protected inertia, then
for every level `N`, all finite sets `S` and `B` of places and every `q ≥ dim H_∅` there is a
Taylor–Wiles datum of level `N` with exactly `q` places, outside `S ∪ B` and of degree one over `ℚ`,
whose set of places `Q` satisfies `H_Q = 0`
(`TauCeti.GaloisRep.TaylorWilesDatum.exists_unramifiedOutsideH1_union_inf_locallyTrivialH1_eq_bot`).
The set `S` is arbitrary and unrelated to `T`; in applications it contains `T` and the protected
places.

For a finite module `M`, `μ_p ⊂ F` and finite sets `T` and `P`,
`TauCeti.GaloisRep.TaylorWilesDatum.exists_unipotentInertiaDualSelmerH1_eq_bot` states this for the
dual Selmer group with the conditions `L_v^⊥` at `P`, when `ρbar` is protected at some place of `P`
prime to `p`. There `H_∅` is finite (`TauCeti.GaloisRep.finite_unramifiedOutsideH1`), and the
rational primes below the datum are also unramified in `F`. As its places have degree one, these
rational primes split completely in every subfield of `F` that is Galois over `ℚ`
(`NumberField.ncard_primesOver_under_eq_finrank`).

The classes of `H_∅` vanish on the protected inertia group, so the Taylor–Wiles data come from
`TauCeti.GaloisRep.TaylorWilesDatum.exists_of_range_eq_range_mapGL`; this is where the protected
place excludes the exceptional class of `H¹(SL(2, 𝔽₅), ad⁰)`, which Taylor–Wiles places alone cannot
detect. In the form `TauCeti.GaloisRep.TaylorWilesDatum.exists_inf_locallyTrivialH1_eq_bot` they
apply to any finite-dimensional space of classes vanishing on a protected subgroup. A class of `H_Q`
is trivial on the decomposition groups above `Q`, hence unramified there, so it lies in `H_∅` and
vanishes at every place of the datum; it is therefore zero.

## Main results

* `TauCeti.GaloisRep.TaylorWilesDatum.exists_inf_locallyTrivialH1_eq_bot`: Taylor–Wiles data `Q`
  such that no nonzero class of a given space, vanishing on a protected subgroup, is locally trivial
  at `Q`.
* `TauCeti.GaloisRep.TaylorWilesDatum.exists_unramifiedOutsideH1_union_inf_locallyTrivialH1_eq_bot`:
  Taylor–Wiles data `Q` with `H_Q = 0`, for an image conjugate to `SL(2, 𝔽_p)` and a protected
  place.
* `TauCeti.GaloisRep.TaylorWilesDatum.exists_unipotentInertiaDualSelmerH1_eq_bot`: the same for the
  dual Selmer group with the conditions `L_v^⊥` at `P`, with the rational primes below `Q`
  unramified in `F` and split in its Galois subfields.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*, GitHub
  release v1.0.0 (2026), Lemma 3.4 and its proof.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §5.6.
-/

public section

open IsDedekindDomain Matrix NumberField TauCeti.ContCohomology
open scoped MatrixGroups

namespace TauCeti.GaloisRep

universe u v

section Unramified

variable {F : Type u} [Field F] [NumberField F] {k : Type u} [Field k]
  {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type v} [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M] [SMulCommClass (Field.absoluteGaloisGroup F) k M]
  [ContinuousConstSMul k M]

/-- **Taylor–Wiles data killing a space of classes.** Let `p ≥ 5`, let `ρbar` have open kernel and
image conjugate to `SL(2, 𝔽_p)` after a change of coefficients `f : k →+* K` to a field `K` of
characteristic `p`, and let `M ≅ ad⁰ ρbar`. Let `V` be a finite-dimensional space of classes in
`H¹(G_F, M)` that vanish on a subgroup `I` at which `ρbar` is protected. Then for every level `N`,
all finite sets `S` and `B` of places and every `q ≥ dim V` there is a Taylor–Wiles datum `Q` of
level `N` with exactly `q` places, outside `S` and `B` and all of residue degree one over `ℚ`, such
that no nonzero class of `V` is locally trivial at `Q`. -/
theorem TaylorWilesDatum.exists_inf_locallyTrivialH1_eq_bot {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {K : Type*} [Field K] [Algebra (ZMod p) K] (f : k →+* K) (P : GL (Fin 2) K)
    (hρ : ((MulAut.conj P).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρbar)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    (hρo : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F)))
    (ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M),
      ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
    {I : Subgroup (Field.absoluteGaloisGroup F)} (hprot : ρbar.IsProtectedAt I)
    (V : Submodule k (H1 (Field.absoluteGaloisGroup F) M)) [FiniteDimensional k V]
    (hV : ∀ x ∈ V, explicitRes1 (Field.absoluteGaloisGroup F) M I x = 0)
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) (N : ℕ)
    (B : Finset (HeightOneSpectrum (𝓞 F))) {q : ℕ} (hq : Module.finrank k V ≤ q) :
    ∃ D : TaylorWilesDatum ρbar S p N, D.places.card = q ∧ Disjoint D.places B ∧
      (∀ w ∈ D.places, w.asIdeal.inertiaDeg ℤ = 1) ∧ V ⊓ locallyTrivialH1 F k M D.places = ⊥ := by
  obtain ⟨D, hcard, hB, hdeg, hD⟩ := TaylorWilesDatum.exists_of_range_eq_range_mapGL hp f P hρ hρo
    ψ hψ (by rw [Ne, Subgroup.map_eq_bot_iff]; exact hprot.not_le_ker) hprot.isNilpotent_sub_one
    V hV hS N B hq
  refine ⟨D, hcard, hB, hdeg, eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot k).2 ?_⟩
  -- A class of `V` locally trivial at `Q` vanishes on a decomposition group above each place.
  refine hD x (Submodule.mem_inf.1 hx).1 fun w hw ↦ ?_
  obtain ⟨Qw, hQw, hQww⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure (𝓞 F) (AlgebraicClosure F)) w.asIdeal
  have hQww : Qw.under (𝓞 F) = w.asIdeal := ((Ideal.liesOver_iff _ _).1 hQww).symm
  exact ⟨Qw, hQw, hQww, mem_locallyTrivialH1_iff.1 (Submodule.mem_inf.1 hx).2 w hw Qw hQw hQww⟩

/-- **Taylor–Wiles primes with a protected place.** Let `p ≥ 5` and let `ρbar` have open kernel
and image conjugate to `SL(2, 𝔽_p)` after a change of coefficients `f : k →+* K` to a field `K` of
characteristic `p`. Let `M` be a discrete `G_F`-module identified with `ad⁰ ρbar` by an equivariant
`k`-linear isomorphism `ψ`, let `T` be a set of finite places, and suppose `ρbar` is protected at
the inertia group of a maximal ideal above a place `v ∉ T`. If the classes unramified outside `T`
form a finite-dimensional space `H_∅`, then for every level `N`, every finite set `S` of places,
every finite set `B` of places and every `q ≥ dim H_∅` there is a Taylor–Wiles datum `Q` of level
`N` with exactly `q` places, outside `S` and `B` and all of residue degree one over `ℚ`, such that
no nonzero class is unramified outside `T ∪ Q` and locally trivial at `Q`. -/
theorem TaylorWilesDatum.exists_unramifiedOutsideH1_union_inf_locallyTrivialH1_eq_bot {p : ℕ}
    [Fact p.Prime] (hp : 5 ≤ p) {K : Type*} [Field K] [Algebra (ZMod p) K] (f : k →+* K)
    (P : GL (Fin 2) K)
    (hρ : ((MulAut.conj P).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρbar)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    (hρo : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F)))
    (ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M),
      ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
    {T : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∉ T)
    {Qv : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} (hQv : Qv.IsMaximal)
    (hQvv : Qv.under (𝓞 F) = v.asIdeal) (hprot : ρbar.IsProtectedAt (inertiaGroup F Qv))
    [FiniteDimensional k (unramifiedOutsideH1 F k M T)] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : S.Finite) (N : ℕ) (B : Finset (HeightOneSpectrum (𝓞 F))) {q : ℕ}
    (hq : Module.finrank k (unramifiedOutsideH1 F k M T) ≤ q) :
    ∃ D : TaylorWilesDatum ρbar S p N, D.places.card = q ∧ Disjoint D.places B ∧
      (∀ w ∈ D.places, w.asIdeal.inertiaDeg ℤ = 1) ∧
      unramifiedOutsideH1 F k M (T ∪ D.places) ⊓ locallyTrivialH1 F k M D.places = ⊥ := by
  -- The classes unramified outside `T` vanish on the protected inertia group at `Qv`.
  obtain ⟨D, hcard, hB, hdeg, hD⟩ := TaylorWilesDatum.exists_inf_locallyTrivialH1_eq_bot hp f P hρ
    hρo ψ hψ hprot (unramifiedOutsideH1 F k M T)
    (fun x hx ↦ mem_unramifiedOutsideH1_iff.1 hx v hvT Qv hQv hQvv) hS N B hq
  -- A class of `H_Q` is unramified at `Q`, so it lies in `H_∅`.
  exact ⟨D, hcard, hB, hdeg, eq_bot_iff.2 <|
    (le_inf (unramifiedOutsideH1_union_inf_locallyTrivialH1_le T _) inf_le_right).trans hD.le⟩

end Unramified

/-- **Taylor–Wiles primes with a protected place: vanishing of the dual Selmer group.** Let `F`
contain a primitive `p`-th root of unity `ζ`, with `p ≥ 5`, and let `ρbar` be a representation over
a field `k` of characteristic `p`, with open kernel and image conjugate to `SL(2, 𝔽_p)` after a
change of coefficients `f : k →+* K`. Let `M` be a finite module with `M ≅ ad⁰ ρbar`, which is also
`ad⁰ ρbar(1)` as `μ_p ⊂ F`; so `k` is finite. Let `T` and `P` be finite sets of finite places, and
let `H_Q` be the dual Selmer group with the dual unipotent-inertia condition at `P` and no condition
at the other places of `T` (`unipotentInertiaDualSelmerH1`). Suppose that `ρbar` is protected at
some place of `P` prime to `p`.

Then for every level `N`, every finite set `B` of places and every `r ≥ dim H_∅` there is a
Taylor–Wiles datum `Q` of level `N` with exactly `r` places, outside `T ∪ P ∪ B`, such that
`H_Q = 0`. Its places have degree one over `ℚ`, and the rational primes below them are unramified in
`F` and split completely in every subfield of `F` that is Galois over `ℚ`, in particular in every
quadratic subfield. -/
theorem TaylorWilesDatum.exists_unipotentInertiaDualSelmerH1_eq_bot {F k M : Type} [Field F]
    [NumberField F] [Field k] {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k}
    [AddCommGroup M] [Module k M] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [ContinuousSMul (Field.absoluteGaloisGroup F) M]
    [SMulCommClass (Field.absoluteGaloisGroup F) k M] [ContinuousConstSMul k M]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] (hp : 5 ≤ p) {K : Type*} [Field K]
    [Algebra (ZMod p) K] (f : k →+* K) (C : GL (Fin 2) K)
    (hρ : ((MulAut.conj C).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρbar)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    (hρo : IsOpen (ρbar.ker : Set (Field.absoluteGaloisGroup F)))
    (ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hψ : ∀ (g : Field.absoluteGaloisGroup F) (m : M),
      ψ (g • m) = adZeroRepresentation ρbar g (ψ m))
    {ζ : F} (hζ : IsPrimitiveRoot ζ p) {T P : Set (HeightOneSpectrum (𝓞 F))} (hT : T.Finite)
    (hP : P.Finite) {v : HeightOneSpectrum (𝓞 F)} (hvP : v ∈ P) (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    {j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)}
    (hprot : (v.localRestriction j ρbar).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)))
    (N : ℕ) (B : Finset (HeightOneSpectrum (𝓞 F))) {r : ℕ}
    (hr : Module.finrank k (unipotentInertiaDualSelmerH1 hψ hζ T P ∅) ≤ r) :
    ∃ D : TaylorWilesDatum ρbar (T ∪ P) p N, D.places.card = r ∧ Disjoint D.places B ∧
      (∀ w ∈ D.places, w.asIdeal.inertiaDeg ℤ = 1 ∧
        Algebra.IsUnramifiedIn (𝓞 F) (w.asIdeal.under ℤ) ∧
        ∀ (E : IntermediateField ℚ F) [IsGalois ℚ E],
          ((w.asIdeal.under ℤ).primesOver (𝓞 E)).ncard = Module.finrank ℚ E) ∧
      unipotentInertiaDualSelmerH1 hψ hζ T P D.places = ⊥ := by
  classical
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have h2 : (2 : k) ≠ 0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff k p 2).1 (Nat.not_dvd_of_pos_of_lt two_pos (by lia))
  -- `H_∅` is finite-dimensional, as its classes are unramified outside `T ∪ P`.
  have := finite_unramifiedOutsideH1 (hT.union hP) k M
  have hle : unipotentInertiaDualSelmerH1 hψ hζ T P ∅ ≤ unramifiedOutsideH1 F k M (T ∪ P) :=
    fun x hx ↦ by simpa using (mem_unipotentInertiaDualSelmerH1_iff hψ hζ |>.1 hx).1
  have := Submodule.finiteDimensional_of_le hle
  -- Its classes satisfy the dual condition at `v`, so they vanish on inertia there.
  have hV (x) (hx : x ∈ unipotentInertiaDualSelmerH1 hψ hζ T P ∅) :=
    (mem_globalUnipotentInertiaDualH1_iff_explicitRes1_eq_zero v j hψ hζ hρo h2 hvp hprot).1
      ((mem_unipotentInertiaDualSelmerH1_iff hψ hζ |>.1 hx).2.1 v hvP j)
  rw [isProtectedAt_localRestriction_iff_map] at hprot
  -- Avoid also the places above the rational primes ramified in `F`.
  have hram := finite_setOf_not_isUnramifiedIn_under_int F
  obtain ⟨D, hcard, hDB, hdeg, hD⟩ := TaylorWilesDatum.exists_inf_locallyTrivialH1_eq_bot hp f C hρ
    hρo ψ hψ hprot _ hV (hT.union hP) N (B ∪ hram.toFinset) hr
  rw [Finset.disjoint_union_right] at hDB
  refine ⟨D, hcard, hDB.1, fun w hw ↦ ?_,
    (unipotentInertiaDualSelmerH1_eq_empty_inf_locallyTrivialH1 hψ hζ).trans hD⟩
  have hw' : Algebra.IsUnramifiedIn (𝓞 F) (w.asIdeal.under ℤ) := by
    simpa using Finset.disjoint_left.1 hDB.2 hw
  exact ⟨hdeg w hw, hw', fun E _ ↦ ncard_primesOver_under_eq_finrank ℚ E w.asIdeal
    (Ideal.ramificationIdx_eq_one_iff.2 (hw' w.asIdeal inferInstance inferInstance)) (hdeg w hw)⟩

end TauCeti.GaloisRep
