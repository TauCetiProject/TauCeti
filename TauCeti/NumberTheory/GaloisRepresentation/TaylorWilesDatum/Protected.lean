/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected
public import TauCeti.NumberTheory.GaloisRepresentation.TaylorWilesDatum.Existence
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology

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

It is a model of the dual Selmer group that imposes at each place `v ∉ T ∪ Q` where `ρbar` is
protected the dual condition `L_v^⊥` of the unipotent-inertia condition. For such `v` not above `p`
and a continuous homomorphism `φ : G_{F_v} → G_F` along which `ρbar` is locally constant, a global
class satisfies `L_v^⊥` exactly when it vanishes on the image `φ(I_{F_v})` of local inertia
(`MonoidHom.IsProtectedAt.explicitRes1_map_eq_zero_iff_forall_dualityMap1_eq_zero`). The comparison
of `φ(I_{F_v})` with the inertia group of a prime of `F^alg` above `v`, which would turn the dual
condition into the condition of `H_Q` at `v`, is not formalized here.

If `H_∅` is finite-dimensional and some prime above a place outside `T` has protected inertia, then
for every level `N`, all finite sets `S` and `B` of places and every `q ≥ dim H_∅` there is a
Taylor–Wiles datum of level `N` with exactly `q` places, outside `S ∪ B` and of degree one over `ℚ`,
whose set of places `Q` satisfies `H_Q = 0`
(`TauCeti.GaloisRep.TaylorWilesDatum.exists_unramifiedOutsideH1_union_inf_locallyTrivialH1_eq_bot`).
The set `S` is arbitrary and unrelated to `T`; in applications it contains `T` and the protected
places. When `T` is finite and `M` is finite, as for a finite field `k`, and `M` lies in the
universe of `F`, `H_∅` is finite (`TauCeti.GaloisRep.finite_unramifiedOutsideH1`), so the
finite-dimensionality hypothesis holds.

The classes of `H_∅` vanish on the protected inertia group, so the Taylor–Wiles data come from
`TauCeti.GaloisRep.TaylorWilesDatum.exists_of_range_eq_range_mapGL`; this is where the protected
place excludes the exceptional class of `H¹(SL(2, 𝔽₅), ad⁰)`, which Taylor–Wiles places alone
cannot detect. A class of `H_Q` is trivial on the decomposition groups above `Q`, hence unramified
there, so it lies in `H_∅` and vanishes at every place of the datum; it is therefore zero.

## Main results

* `TauCeti.GaloisRep.TaylorWilesDatum.exists_unramifiedOutsideH1_union_inf_locallyTrivialH1_eq_bot`:
  Taylor–Wiles data `Q` with `H_Q = 0`, for an image conjugate to `SL(2, 𝔽_p)` and a protected
  place.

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

variable {F : Type u} [Field F] [NumberField F] {k : Type u} [Field k]
  {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {M : Type v} [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M] [SMulCommClass (Field.absoluteGaloisGroup F) k M]
  [ContinuousConstSMul k M]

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
  have hV (x) (hx : x ∈ unramifiedOutsideH1 F k M T) :
      explicitRes1 (Field.absoluteGaloisGroup F) M (inertiaGroup F Qv) x = 0 :=
    mem_unramifiedOutsideH1_iff.1 hx v hvT Qv hQv hQvv
  obtain ⟨D, hcard, hB, hdeg, hD⟩ := TaylorWilesDatum.exists_of_range_eq_range_mapGL hp f P hρ hρo
    ψ hψ (by rw [Ne, Subgroup.map_eq_bot_iff]; exact hprot.not_le_ker) hprot.isNilpotent_sub_one
    (unramifiedOutsideH1 F k M T) hV hS N B hq
  refine ⟨D, hcard, hB, hdeg, eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot k).2 ?_⟩
  -- A class of `H_Q` lies in `H_∅` and vanishes on a decomposition group above each place of `Q`.
  refine hD x (unramifiedOutsideH1_union_inf_locallyTrivialH1_le T _ hx) fun w hw ↦ ?_
  obtain ⟨Qw, hQw, hQww⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure (𝓞 F) (AlgebraicClosure F)) w.asIdeal
  have hQww : Qw.under (𝓞 F) = w.asIdeal := ((Ideal.liesOver_iff _ _).1 hQww).symm
  exact ⟨Qw, hQw, hQww, mem_locallyTrivialH1_iff.1 (Submodule.mem_inf.1 hx).2 w hw Qw hQw hQww⟩

end TauCeti.GaloisRep
